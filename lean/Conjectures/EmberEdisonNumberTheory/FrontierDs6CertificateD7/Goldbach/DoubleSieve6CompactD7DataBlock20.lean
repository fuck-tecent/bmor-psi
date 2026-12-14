import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6Data225SampleSplit
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersChunks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock9
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock10

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD7DataBlock20 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk181 : List (CompactSampleData 7) := [
  ⟨⟨![17022, 17426, 17904, 18194, 18695, 19697, 20662], 36⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30724444432, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28878650962⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_component0_pos : compactSamplesD7Chunk181.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_component0_neg : compactSamplesD7Chunk181.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_component0 : compactSamplesD7Chunk181.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk181_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk181_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_component1_pos : compactSamplesD7Chunk181.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_component1_neg : compactSamplesD7Chunk181.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_component1 : compactSamplesD7Chunk181.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk181_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk181_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_component2_pos : compactSamplesD7Chunk181.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_component2_neg : compactSamplesD7Chunk181.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_component2 : compactSamplesD7Chunk181.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk181_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk181_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_component3_pos : compactSamplesD7Chunk181.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_component3_neg : compactSamplesD7Chunk181.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_component3 : compactSamplesD7Chunk181.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk181_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk181_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk181_checked : compactSamplesD7Chunk181.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk181_component0 compactSamplesD7Chunk181_component1 compactSamplesD7Chunk181_component2 compactSamplesD7Chunk181_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk182 : List (CompactSampleData 7) := [
  ⟨⟨![15014, 15436, 16006, 16144, 16732, 17507, 18361], 32⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30755555544, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28874206518⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_component0_pos : compactSamplesD7Chunk182.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_component0_neg : compactSamplesD7Chunk182.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_component0 : compactSamplesD7Chunk182.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk182_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk182_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_component1_pos : compactSamplesD7Chunk182.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_component1_neg : compactSamplesD7Chunk182.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_component1 : compactSamplesD7Chunk182.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk182_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk182_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_component2_pos : compactSamplesD7Chunk182.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_component2_neg : compactSamplesD7Chunk182.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_component2 : compactSamplesD7Chunk182.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk182_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk182_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_component3_pos : compactSamplesD7Chunk182.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_component3_neg : compactSamplesD7Chunk182.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_component3 : compactSamplesD7Chunk182.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk182_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk182_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk182_checked : compactSamplesD7Chunk182.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk182_component0 compactSamplesD7Chunk182_component1 compactSamplesD7Chunk182_component2 compactSamplesD7Chunk182_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk183 : List (CompactSampleData 7) := [
  ⟨⟨![10288, 10804, 10850, 10942, 11618, 12154, 12544], 22⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30746666656, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28874722390⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_component0_pos : compactSamplesD7Chunk183.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_component0_neg : compactSamplesD7Chunk183.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_component0 : compactSamplesD7Chunk183.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk183_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk183_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_component1_pos : compactSamplesD7Chunk183.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_component1_neg : compactSamplesD7Chunk183.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_component1 : compactSamplesD7Chunk183.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk183_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk183_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_component2_pos : compactSamplesD7Chunk183.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_component2_neg : compactSamplesD7Chunk183.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_component2 : compactSamplesD7Chunk183.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk183_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk183_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_component3_pos : compactSamplesD7Chunk183.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_component3_neg : compactSamplesD7Chunk183.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_component3 : compactSamplesD7Chunk183.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk183_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk183_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk183_checked : compactSamplesD7Chunk183.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk183_component0 compactSamplesD7Chunk183_component1 compactSamplesD7Chunk183_component2 compactSamplesD7Chunk183_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk184 : List (CompactSampleData 7) := [
  ⟨⟨![19064, 19597, 19843, 20203, 20491, 21738, 23064], 40⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30733333320, 30955555450⟩, ⟨29760000000, 29610000000⟩, ⟨29760000000, 28878135090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_component0_pos : compactSamplesD7Chunk184.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_component0_neg : compactSamplesD7Chunk184.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_component0 : compactSamplesD7Chunk184.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk184_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk184_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_component1_pos : compactSamplesD7Chunk184.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_component1_neg : compactSamplesD7Chunk184.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_component1 : compactSamplesD7Chunk184.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk184_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk184_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_component2_pos : compactSamplesD7Chunk184.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_component2_neg : compactSamplesD7Chunk184.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_component2 : compactSamplesD7Chunk184.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk184_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk184_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_component3_pos : compactSamplesD7Chunk184.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_component3_neg : compactSamplesD7Chunk184.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_component3 : compactSamplesD7Chunk184.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk184_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk184_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk184_checked : compactSamplesD7Chunk184.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk184_component0 compactSamplesD7Chunk184_component1 compactSamplesD7Chunk184_component2 compactSamplesD7Chunk184_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk185 : List (CompactSampleData 7) := [
  ⟨⟨![15974, 16540, 16814, 17354, 17670, 18472, 19576], 34⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30764444432, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28873690646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_component0_pos : compactSamplesD7Chunk185.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_component0_neg : compactSamplesD7Chunk185.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_component0 : compactSamplesD7Chunk185.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk185_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk185_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_component1_pos : compactSamplesD7Chunk185.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_component1_neg : compactSamplesD7Chunk185.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_component1 : compactSamplesD7Chunk185.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk185_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk185_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_component2_pos : compactSamplesD7Chunk185.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_component2_neg : compactSamplesD7Chunk185.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_component2 : compactSamplesD7Chunk185.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk185_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk185_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_component3_pos : compactSamplesD7Chunk185.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_component3_neg : compactSamplesD7Chunk185.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_component3 : compactSamplesD7Chunk185.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk185_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk185_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk185_checked : compactSamplesD7Chunk185.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk185_component0 compactSamplesD7Chunk185_component1 compactSamplesD7Chunk185_component2 compactSamplesD7Chunk185_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk186 : List (CompactSampleData 7) := [
  ⟨⟨![16518, 17198, 17439, 17578, 17856, 19036, 20375], 35⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30773333320, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28873174774⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_component0_pos : compactSamplesD7Chunk186.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_component0_neg : compactSamplesD7Chunk186.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_component0 : compactSamplesD7Chunk186.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk186_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk186_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_component1_pos : compactSamplesD7Chunk186.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_component1_neg : compactSamplesD7Chunk186.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_component1 : compactSamplesD7Chunk186.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk186_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk186_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_component2_pos : compactSamplesD7Chunk186.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_component2_neg : compactSamplesD7Chunk186.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_component2 : compactSamplesD7Chunk186.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk186_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk186_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_component3_pos : compactSamplesD7Chunk186.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_component3_neg : compactSamplesD7Chunk186.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_component3 : compactSamplesD7Chunk186.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk186_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk186_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk186_checked : compactSamplesD7Chunk186.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk186_component0 compactSamplesD7Chunk186_component1 compactSamplesD7Chunk186_component2 compactSamplesD7Chunk186_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk187 : List (CompactSampleData 7) := [
  ⟨⟨![35275, 35592, 35888, 36215, 37823, 39989, 42018], 73⟩, ⟨⟨29550000000, 29640000000⟩, ⟨30693333320, 30955555450⟩, ⟨29760000000, 29630000000⟩, ⟨29760000000, 28883095406⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_component0_pos : compactSamplesD7Chunk187.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_component0_neg : compactSamplesD7Chunk187.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_component0 : compactSamplesD7Chunk187.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk187_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk187_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_component1_pos : compactSamplesD7Chunk187.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_component1_neg : compactSamplesD7Chunk187.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_component1 : compactSamplesD7Chunk187.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk187_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk187_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_component2_pos : compactSamplesD7Chunk187.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_component2_neg : compactSamplesD7Chunk187.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_component2 : compactSamplesD7Chunk187.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk187_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk187_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_component3_pos : compactSamplesD7Chunk187.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_component3_neg : compactSamplesD7Chunk187.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_component3 : compactSamplesD7Chunk187.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk187_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk187_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk187_checked : compactSamplesD7Chunk187.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk187_component0 compactSamplesD7Chunk187_component1 compactSamplesD7Chunk187_component2 compactSamplesD7Chunk187_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk188 : List (CompactSampleData 7) := [
  ⟨⟨![28291, 28636, 28937, 29402, 30843, 32409, 33882], 59⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30724444432, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28878650962⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_component0_pos : compactSamplesD7Chunk188.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_component0_neg : compactSamplesD7Chunk188.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_component0 : compactSamplesD7Chunk188.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk188_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk188_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_component1_pos : compactSamplesD7Chunk188.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_component1_neg : compactSamplesD7Chunk188.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_component1 : compactSamplesD7Chunk188.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk188_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk188_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_component2_pos : compactSamplesD7Chunk188.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_component2_neg : compactSamplesD7Chunk188.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_component2 : compactSamplesD7Chunk188.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk188_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk188_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_component3_pos : compactSamplesD7Chunk188.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_component3_neg : compactSamplesD7Chunk188.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_component3 : compactSamplesD7Chunk188.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk188_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk188_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk188_checked : compactSamplesD7Chunk188.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk188_component0 compactSamplesD7Chunk188_component1 compactSamplesD7Chunk188_component2 compactSamplesD7Chunk188_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk189 : List (CompactSampleData 7) := [
  ⟨⟨![20494, 20857, 21227, 21337, 22621, 23631, 24633], 43⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30755555544, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28874206518⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_component0_pos : compactSamplesD7Chunk189.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_component0_neg : compactSamplesD7Chunk189.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_component0 : compactSamplesD7Chunk189.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk189_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk189_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_component1_pos : compactSamplesD7Chunk189.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_component1_neg : compactSamplesD7Chunk189.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_component1 : compactSamplesD7Chunk189.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk189_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk189_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_component2_pos : compactSamplesD7Chunk189.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_component2_neg : compactSamplesD7Chunk189.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_component2 : compactSamplesD7Chunk189.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk189_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk189_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_component3_pos : compactSamplesD7Chunk189.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_component3_neg : compactSamplesD7Chunk189.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_component3 : compactSamplesD7Chunk189.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk189_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk189_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk189_checked : compactSamplesD7Chunk189.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk189_component0 compactSamplesD7Chunk189_component1 compactSamplesD7Chunk189_component2 compactSamplesD7Chunk189_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk190 : List (CompactSampleData 7) := [
  ⟨⟨![30777, 31056, 31649, 31989, 32980, 34979, 36970], 64⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30733333320, 30955555450⟩, ⟨29760000000, 29610000000⟩, ⟨29760000000, 28878135090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_component0_pos : compactSamplesD7Chunk190.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_component0_neg : compactSamplesD7Chunk190.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_component0 : compactSamplesD7Chunk190.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk190_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk190_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_component1_pos : compactSamplesD7Chunk190.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_component1_neg : compactSamplesD7Chunk190.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_component1 : compactSamplesD7Chunk190.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk190_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk190_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_component2_pos : compactSamplesD7Chunk190.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_component2_neg : compactSamplesD7Chunk190.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_component2 : compactSamplesD7Chunk190.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk190_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk190_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_component3_pos : compactSamplesD7Chunk190.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_component3_neg : compactSamplesD7Chunk190.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_component3 : compactSamplesD7Chunk190.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk190_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk190_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk190_checked : compactSamplesD7Chunk190.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk190_component0 compactSamplesD7Chunk190_component1 compactSamplesD7Chunk190_component2 compactSamplesD7Chunk190_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk191 : List (CompactSampleData 7) := [
  ⟨⟨![25734, 26041, 26667, 27191, 28118, 29551, 31098], 54⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30764444432, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28873690646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_component0_pos : compactSamplesD7Chunk191.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_component0_neg : compactSamplesD7Chunk191.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_component0 : compactSamplesD7Chunk191.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk191_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk191_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_component1_pos : compactSamplesD7Chunk191.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_component1_neg : compactSamplesD7Chunk191.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_component1 : compactSamplesD7Chunk191.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk191_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk191_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_component2_pos : compactSamplesD7Chunk191.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_component2_neg : compactSamplesD7Chunk191.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_component2 : compactSamplesD7Chunk191.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk191_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk191_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_component3_pos : compactSamplesD7Chunk191.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_component3_neg : compactSamplesD7Chunk191.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_component3 : compactSamplesD7Chunk191.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk191_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk191_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk191_checked : compactSamplesD7Chunk191.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk191_component0 compactSamplesD7Chunk191_component1 compactSamplesD7Chunk191_component2 compactSamplesD7Chunk191_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk192 : List (CompactSampleData 7) := [
  ⟨⟨![19380, 19705, 20446, 20602, 21533, 22387, 23547], 41⟩, ⟨⟨29670000000, 29640000000⟩, ⟨30795555544, 30955555450⟩, ⟨29760000000, 29550000000⟩, ⟨29760000000, 28869246202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_component0_pos : compactSamplesD7Chunk192.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_component0_neg : compactSamplesD7Chunk192.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_component0 : compactSamplesD7Chunk192.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk192_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk192_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_component1_pos : compactSamplesD7Chunk192.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_component1_neg : compactSamplesD7Chunk192.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_component1 : compactSamplesD7Chunk192.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk192_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk192_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_component2_pos : compactSamplesD7Chunk192.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_component2_neg : compactSamplesD7Chunk192.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_component2 : compactSamplesD7Chunk192.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk192_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk192_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_component3_pos : compactSamplesD7Chunk192.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_component3_neg : compactSamplesD7Chunk192.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_component3 : compactSamplesD7Chunk192.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk192_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk192_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk192_checked : compactSamplesD7Chunk192.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk192_component0 compactSamplesD7Chunk192_component1 compactSamplesD7Chunk192_component2 compactSamplesD7Chunk192_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk193 : List (CompactSampleData 7) := [
  ⟨⟨![12273, 12725, 12771, 12863, 13779, 14344, 14845], 26⟩, ⟨⟨29670000000, 29640000000⟩, ⟨30786666656, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28869762074⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_component0_pos : compactSamplesD7Chunk193.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_component0_neg : compactSamplesD7Chunk193.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_component0 : compactSamplesD7Chunk193.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk193_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk193_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_component1_pos : compactSamplesD7Chunk193.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_component1_neg : compactSamplesD7Chunk193.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_component1 : compactSamplesD7Chunk193.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk193_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk193_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_component2_pos : compactSamplesD7Chunk193.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_component2_neg : compactSamplesD7Chunk193.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_component2 : compactSamplesD7Chunk193.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk193_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk193_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_component3_pos : compactSamplesD7Chunk193.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_component3_neg : compactSamplesD7Chunk193.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_component3 : compactSamplesD7Chunk193.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk193_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk193_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk193_checked : compactSamplesD7Chunk193.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk193_component0 compactSamplesD7Chunk193_component1 compactSamplesD7Chunk193_component2 compactSamplesD7Chunk193_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk194 : List (CompactSampleData 7) := [
  ⟨⟨![23507, 23897, 24115, 24631, 25122, 26694, 28434], 49⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30773333320, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28873174774⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_component0_pos : compactSamplesD7Chunk194.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_component0_neg : compactSamplesD7Chunk194.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_component0 : compactSamplesD7Chunk194.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk194_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk194_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_component1_pos : compactSamplesD7Chunk194.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_component1_neg : compactSamplesD7Chunk194.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_component1 : compactSamplesD7Chunk194.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk194_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk194_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_component2_pos : compactSamplesD7Chunk194.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_component2_neg : compactSamplesD7Chunk194.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_component2 : compactSamplesD7Chunk194.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk194_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk194_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_component3_pos : compactSamplesD7Chunk194.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_component3_neg : compactSamplesD7Chunk194.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_component3 : compactSamplesD7Chunk194.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk194_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk194_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk194_checked : compactSamplesD7Chunk194.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk194_component0 compactSamplesD7Chunk194_component1 compactSamplesD7Chunk194_component2 compactSamplesD7Chunk194_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk195 : List (CompactSampleData 7) := [
  ⟨⟨![18942, 19374, 19620, 20362, 20770, 21804, 23128], 40⟩, ⟨⟨29670000000, 29640000000⟩, ⟨30804444432, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28868730330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_component0_pos : compactSamplesD7Chunk195.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_component0_neg : compactSamplesD7Chunk195.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_component0 : compactSamplesD7Chunk195.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk195_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk195_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_component1_pos : compactSamplesD7Chunk195.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_component1_neg : compactSamplesD7Chunk195.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_component1 : compactSamplesD7Chunk195.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk195_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk195_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_component2_pos : compactSamplesD7Chunk195.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_component2_neg : compactSamplesD7Chunk195.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_component2 : compactSamplesD7Chunk195.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk195_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk195_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_component3_pos : compactSamplesD7Chunk195.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_component3_neg : compactSamplesD7Chunk195.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_component3 : compactSamplesD7Chunk195.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk195_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk195_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk195_checked : compactSamplesD7Chunk195.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk195_component0 compactSamplesD7Chunk195_component1 compactSamplesD7Chunk195_component2 compactSamplesD7Chunk195_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk196 : List (CompactSampleData 7) := [
  ⟨⟨![16151, 16644, 16857, 16982, 17357, 18480, 19929], 34⟩, ⟨⟨29670000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_component0_pos : compactSamplesD7Chunk196.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_component0_neg : compactSamplesD7Chunk196.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_component0 : compactSamplesD7Chunk196.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk196_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk196_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_component1_pos : compactSamplesD7Chunk196.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_component1_neg : compactSamplesD7Chunk196.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_component1 : compactSamplesD7Chunk196.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk196_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk196_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_component2_pos : compactSamplesD7Chunk196.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_component2_neg : compactSamplesD7Chunk196.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_component2 : compactSamplesD7Chunk196.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk196_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk196_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_component3_pos : compactSamplesD7Chunk196.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_component3_neg : compactSamplesD7Chunk196.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_component3 : compactSamplesD7Chunk196.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk196_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk196_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk196_checked : compactSamplesD7Chunk196.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk196_component0 compactSamplesD7Chunk196_component1 compactSamplesD7Chunk196_component2 compactSamplesD7Chunk196_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk197 : List (CompactSampleData 7) := [
  ⟨⟨![7182, 7256, 7293, 7367, 7959, 8416, 8527], 15⟩, ⟨⟨29710000000, 29640000000⟩, ⟨30817777768, 30955555450⟩, ⟨29760000000, 29510000000⟩, ⟨29760000000, 28865317630⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_component0_pos : compactSamplesD7Chunk197.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_component0_neg : compactSamplesD7Chunk197.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_component0 : compactSamplesD7Chunk197.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk197_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk197_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_component1_pos : compactSamplesD7Chunk197.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_component1_neg : compactSamplesD7Chunk197.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_component1 : compactSamplesD7Chunk197.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk197_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk197_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_component2_pos : compactSamplesD7Chunk197.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_component2_neg : compactSamplesD7Chunk197.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_component2 : compactSamplesD7Chunk197.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk197_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk197_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_component3_pos : compactSamplesD7Chunk197.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_component3_neg : compactSamplesD7Chunk197.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_component3 : compactSamplesD7Chunk197.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk197_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk197_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk197_checked : compactSamplesD7Chunk197.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk197_component0 compactSamplesD7Chunk197_component1 compactSamplesD7Chunk197_component2 compactSamplesD7Chunk197_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk198 : List (CompactSampleData 7) := [
  ⟨⟨![32378, 32508, 32726, 33979, 34210, 36232, 39167], 67⟩, ⟨⟨29670000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_component0_pos : compactSamplesD7Chunk198.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_component0_neg : compactSamplesD7Chunk198.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_component0 : compactSamplesD7Chunk198.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk198_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk198_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_component1_pos : compactSamplesD7Chunk198.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_component1_neg : compactSamplesD7Chunk198.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_component1 : compactSamplesD7Chunk198.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk198_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk198_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_component2_pos : compactSamplesD7Chunk198.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_component2_neg : compactSamplesD7Chunk198.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_component2 : compactSamplesD7Chunk198.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk198_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk198_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_component3_pos : compactSamplesD7Chunk198.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_component3_neg : compactSamplesD7Chunk198.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_component3 : compactSamplesD7Chunk198.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk198_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk198_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk198_checked : compactSamplesD7Chunk198.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk198_component0 compactSamplesD7Chunk198_component1 compactSamplesD7Chunk198_component2 compactSamplesD7Chunk198_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_misc : geometryD7Chunk022Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_vertices01 : sliceAll geometryD7Chunk022Packet.geometry.vertices (geometryD7Chunk022Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_vertices02 : sliceAll geometryD7Chunk022Packet.geometry.vertices (geometryD7Chunk022Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_vertices03 : sliceAll geometryD7Chunk022Packet.geometry.vertices (geometryD7Chunk022Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_vertices_all : sliceLedger geometryD7Chunk022Packet.geometry.vertices (geometryD7Chunk022Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk022_vertices01, geometryD7Chunk022_vertices02, geometryD7Chunk022_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_planes01 : sliceAll geometryD7Chunk022Packet.geometry.planes (fun G => G.check geometryD7Chunk022Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_planes02 : sliceAll geometryD7Chunk022Packet.geometry.planes (fun G => G.check geometryD7Chunk022Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_planes_all : sliceLedger geometryD7Chunk022Packet.geometry.planes (fun G => G.check geometryD7Chunk022Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk022_planes01, geometryD7Chunk022_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_pairs01 : sliceAll (List.range geometryD7Chunk022Packet.geometry.faces.length) geometryD7Chunk022Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_pairs02 : sliceAll (List.range geometryD7Chunk022Packet.geometry.faces.length) geometryD7Chunk022Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_pairs03 : sliceAll (List.range geometryD7Chunk022Packet.geometry.faces.length) geometryD7Chunk022Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_pairs_all : sliceLedger (List.range geometryD7Chunk022Packet.geometry.faces.length) geometryD7Chunk022Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk022_pairs01, geometryD7Chunk022_pairs02, geometryD7Chunk022_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_rows01 : sliceAll (List.finRange geometryD7Chunk022Packet.masses.length) (geometryD7Chunk022Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_rows02 : sliceAll (List.finRange geometryD7Chunk022Packet.masses.length) (geometryD7Chunk022Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_rows03 : sliceAll (List.finRange geometryD7Chunk022Packet.masses.length) (geometryD7Chunk022Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_rows04 : sliceAll (List.finRange geometryD7Chunk022Packet.masses.length) (geometryD7Chunk022Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk022_rows_all : sliceLedger (List.finRange geometryD7Chunk022Packet.masses.length) (geometryD7Chunk022Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk022_rows01, geometryD7Chunk022_rows02, geometryD7Chunk022_rows03, geometryD7Chunk022_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_misc : geometryD7Chunk023Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_vertices01 : sliceAll geometryD7Chunk023Packet.geometry.vertices (geometryD7Chunk023Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_vertices02 : sliceAll geometryD7Chunk023Packet.geometry.vertices (geometryD7Chunk023Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_vertices03 : sliceAll geometryD7Chunk023Packet.geometry.vertices (geometryD7Chunk023Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_vertices_all : sliceLedger geometryD7Chunk023Packet.geometry.vertices (geometryD7Chunk023Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk023_vertices01, geometryD7Chunk023_vertices02, geometryD7Chunk023_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_planes01 : sliceAll geometryD7Chunk023Packet.geometry.planes (fun G => G.check geometryD7Chunk023Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_planes02 : sliceAll geometryD7Chunk023Packet.geometry.planes (fun G => G.check geometryD7Chunk023Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_planes_all : sliceLedger geometryD7Chunk023Packet.geometry.planes (fun G => G.check geometryD7Chunk023Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk023_planes01, geometryD7Chunk023_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_pairs01 : sliceAll (List.range geometryD7Chunk023Packet.geometry.faces.length) geometryD7Chunk023Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_pairs02 : sliceAll (List.range geometryD7Chunk023Packet.geometry.faces.length) geometryD7Chunk023Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_pairs03 : sliceAll (List.range geometryD7Chunk023Packet.geometry.faces.length) geometryD7Chunk023Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_pairs_all : sliceLedger (List.range geometryD7Chunk023Packet.geometry.faces.length) geometryD7Chunk023Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk023_pairs01, geometryD7Chunk023_pairs02, geometryD7Chunk023_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_rows01 : sliceAll (List.finRange geometryD7Chunk023Packet.masses.length) (geometryD7Chunk023Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_rows02 : sliceAll (List.finRange geometryD7Chunk023Packet.masses.length) (geometryD7Chunk023Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_rows03 : sliceAll (List.finRange geometryD7Chunk023Packet.masses.length) (geometryD7Chunk023Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_rows04 : sliceAll (List.finRange geometryD7Chunk023Packet.masses.length) (geometryD7Chunk023Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk023_rows_all : sliceLedger (List.finRange geometryD7Chunk023Packet.masses.length) (geometryD7Chunk023Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk023_rows01, geometryD7Chunk023_rows02, geometryD7Chunk023_rows03, geometryD7Chunk023_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_misc : geometryD7Chunk024Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_vertices01 : sliceAll geometryD7Chunk024Packet.geometry.vertices (geometryD7Chunk024Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_vertices02 : sliceAll geometryD7Chunk024Packet.geometry.vertices (geometryD7Chunk024Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_vertices03 : sliceAll geometryD7Chunk024Packet.geometry.vertices (geometryD7Chunk024Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_vertices_all : sliceLedger geometryD7Chunk024Packet.geometry.vertices (geometryD7Chunk024Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk024_vertices01, geometryD7Chunk024_vertices02, geometryD7Chunk024_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_planes01 : sliceAll geometryD7Chunk024Packet.geometry.planes (fun G => G.check geometryD7Chunk024Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_planes02 : sliceAll geometryD7Chunk024Packet.geometry.planes (fun G => G.check geometryD7Chunk024Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_planes03 : sliceAll geometryD7Chunk024Packet.geometry.planes (fun G => G.check geometryD7Chunk024Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_planes_all : sliceLedger geometryD7Chunk024Packet.geometry.planes (fun G => G.check geometryD7Chunk024Packet.geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk024_planes01, geometryD7Chunk024_planes02, geometryD7Chunk024_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_pairs01 : sliceAll (List.range geometryD7Chunk024Packet.geometry.faces.length) geometryD7Chunk024Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_pairs02 : sliceAll (List.range geometryD7Chunk024Packet.geometry.faces.length) geometryD7Chunk024Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_pairs03 : sliceAll (List.range geometryD7Chunk024Packet.geometry.faces.length) geometryD7Chunk024Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_pairs_all : sliceLedger (List.range geometryD7Chunk024Packet.geometry.faces.length) geometryD7Chunk024Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk024_pairs01, geometryD7Chunk024_pairs02, geometryD7Chunk024_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_rows01 : sliceAll (List.finRange geometryD7Chunk024Packet.masses.length) (geometryD7Chunk024Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_rows02 : sliceAll (List.finRange geometryD7Chunk024Packet.masses.length) (geometryD7Chunk024Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_rows03 : sliceAll (List.finRange geometryD7Chunk024Packet.masses.length) (geometryD7Chunk024Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_rows04 : sliceAll (List.finRange geometryD7Chunk024Packet.masses.length) (geometryD7Chunk024Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk024_rows_all : sliceLedger (List.finRange geometryD7Chunk024Packet.masses.length) (geometryD7Chunk024Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk024_rows01, geometryD7Chunk024_rows02, geometryD7Chunk024_rows03, geometryD7Chunk024_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_misc : geometryD7Chunk027Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_vertices01 : sliceAll geometryD7Chunk027Packet.geometry.vertices (geometryD7Chunk027Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_vertices02 : sliceAll geometryD7Chunk027Packet.geometry.vertices (geometryD7Chunk027Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_vertices03 : sliceAll geometryD7Chunk027Packet.geometry.vertices (geometryD7Chunk027Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_vertices_all : sliceLedger geometryD7Chunk027Packet.geometry.vertices (geometryD7Chunk027Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk027_vertices01, geometryD7Chunk027_vertices02, geometryD7Chunk027_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_planes01 : sliceAll geometryD7Chunk027Packet.geometry.planes (fun G => G.check geometryD7Chunk027Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_planes02 : sliceAll geometryD7Chunk027Packet.geometry.planes (fun G => G.check geometryD7Chunk027Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_planes03 : sliceAll geometryD7Chunk027Packet.geometry.planes (fun G => G.check geometryD7Chunk027Packet.geometry) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_planes_all : sliceLedger geometryD7Chunk027Packet.geometry.planes (fun G => G.check geometryD7Chunk027Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk027_planes01, geometryD7Chunk027_planes02, geometryD7Chunk027_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_pairs01 : sliceAll (List.range geometryD7Chunk027Packet.geometry.faces.length) geometryD7Chunk027Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_pairs02 : sliceAll (List.range geometryD7Chunk027Packet.geometry.faces.length) geometryD7Chunk027Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_pairs03 : sliceAll (List.range geometryD7Chunk027Packet.geometry.faces.length) geometryD7Chunk027Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_pairs04 : sliceAll (List.range geometryD7Chunk027Packet.geometry.faces.length) geometryD7Chunk027Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_pairs_all : sliceLedger (List.range geometryD7Chunk027Packet.geometry.faces.length) geometryD7Chunk027Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk027_pairs01, geometryD7Chunk027_pairs02, geometryD7Chunk027_pairs03, geometryD7Chunk027_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_rows01 : sliceAll (List.finRange geometryD7Chunk027Packet.masses.length) (geometryD7Chunk027Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_rows02 : sliceAll (List.finRange geometryD7Chunk027Packet.masses.length) (geometryD7Chunk027Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_rows03 : sliceAll (List.finRange geometryD7Chunk027Packet.masses.length) (geometryD7Chunk027Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_rows04 : sliceAll (List.finRange geometryD7Chunk027Packet.masses.length) (geometryD7Chunk027Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_rows05 : sliceAll (List.finRange geometryD7Chunk027Packet.masses.length) (geometryD7Chunk027Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk027_rows_all : sliceLedger (List.finRange geometryD7Chunk027Packet.masses.length) (geometryD7Chunk027Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk027_rows01, geometryD7Chunk027_rows02, geometryD7Chunk027_rows03, geometryD7Chunk027_rows04, geometryD7Chunk027_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_misc : geometryD7Chunk028Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_vertices01 : sliceAll geometryD7Chunk028Packet.geometry.vertices (geometryD7Chunk028Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_vertices02 : sliceAll geometryD7Chunk028Packet.geometry.vertices (geometryD7Chunk028Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_vertices03 : sliceAll geometryD7Chunk028Packet.geometry.vertices (geometryD7Chunk028Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_vertices_all : sliceLedger geometryD7Chunk028Packet.geometry.vertices (geometryD7Chunk028Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk028_vertices01, geometryD7Chunk028_vertices02, geometryD7Chunk028_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_planes01 : sliceAll geometryD7Chunk028Packet.geometry.planes (fun G => G.check geometryD7Chunk028Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_planes02 : sliceAll geometryD7Chunk028Packet.geometry.planes (fun G => G.check geometryD7Chunk028Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_planes03 : sliceAll geometryD7Chunk028Packet.geometry.planes (fun G => G.check geometryD7Chunk028Packet.geometry) 8 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_planes_all : sliceLedger geometryD7Chunk028Packet.geometry.planes (fun G => G.check geometryD7Chunk028Packet.geometry) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk028_planes01, geometryD7Chunk028_planes02, geometryD7Chunk028_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_pairs01 : sliceAll (List.range geometryD7Chunk028Packet.geometry.faces.length) geometryD7Chunk028Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_pairs02 : sliceAll (List.range geometryD7Chunk028Packet.geometry.faces.length) geometryD7Chunk028Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_pairs03 : sliceAll (List.range geometryD7Chunk028Packet.geometry.faces.length) geometryD7Chunk028Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_pairs_all : sliceLedger (List.range geometryD7Chunk028Packet.geometry.faces.length) geometryD7Chunk028Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk028_pairs01, geometryD7Chunk028_pairs02, geometryD7Chunk028_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_rows01 : sliceAll (List.finRange geometryD7Chunk028Packet.masses.length) (geometryD7Chunk028Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_rows02 : sliceAll (List.finRange geometryD7Chunk028Packet.masses.length) (geometryD7Chunk028Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_rows03 : sliceAll (List.finRange geometryD7Chunk028Packet.masses.length) (geometryD7Chunk028Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_rows04 : sliceAll (List.finRange geometryD7Chunk028Packet.masses.length) (geometryD7Chunk028Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk028_rows_all : sliceLedger (List.finRange geometryD7Chunk028Packet.masses.length) (geometryD7Chunk028Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk028_rows01, geometryD7Chunk028_rows02, geometryD7Chunk028_rows03, geometryD7Chunk028_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_misc : geometryD7Chunk029Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_vertices01 : sliceAll geometryD7Chunk029Packet.geometry.vertices (geometryD7Chunk029Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_vertices02 : sliceAll geometryD7Chunk029Packet.geometry.vertices (geometryD7Chunk029Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_vertices03 : sliceAll geometryD7Chunk029Packet.geometry.vertices (geometryD7Chunk029Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_vertices_all : sliceLedger geometryD7Chunk029Packet.geometry.vertices (geometryD7Chunk029Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk029_vertices01, geometryD7Chunk029_vertices02, geometryD7Chunk029_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_planes01 : sliceAll geometryD7Chunk029Packet.geometry.planes (fun G => G.check geometryD7Chunk029Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_planes02 : sliceAll geometryD7Chunk029Packet.geometry.planes (fun G => G.check geometryD7Chunk029Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_planes03 : sliceAll geometryD7Chunk029Packet.geometry.planes (fun G => G.check geometryD7Chunk029Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_planes04 : sliceAll geometryD7Chunk029Packet.geometry.planes (fun G => G.check geometryD7Chunk029Packet.geometry) 12 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_planes_all : sliceLedger geometryD7Chunk029Packet.geometry.planes (fun G => G.check geometryD7Chunk029Packet.geometry) 0 [4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk029_planes01, geometryD7Chunk029_planes02, geometryD7Chunk029_planes03, geometryD7Chunk029_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_pairs01 : sliceAll (List.range geometryD7Chunk029Packet.geometry.faces.length) geometryD7Chunk029Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_pairs02 : sliceAll (List.range geometryD7Chunk029Packet.geometry.faces.length) geometryD7Chunk029Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_pairs03 : sliceAll (List.range geometryD7Chunk029Packet.geometry.faces.length) geometryD7Chunk029Packet.pairTests 10 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_pairs_all : sliceLedger (List.range geometryD7Chunk029Packet.geometry.faces.length) geometryD7Chunk029Packet.pairTests 0 [5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk029_pairs01, geometryD7Chunk029_pairs02, geometryD7Chunk029_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_rows01 : sliceAll (List.finRange geometryD7Chunk029Packet.masses.length) (geometryD7Chunk029Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_rows02 : sliceAll (List.finRange geometryD7Chunk029Packet.masses.length) (geometryD7Chunk029Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_rows03 : sliceAll (List.finRange geometryD7Chunk029Packet.masses.length) (geometryD7Chunk029Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk029_rows_all : sliceLedger (List.finRange geometryD7Chunk029Packet.masses.length) (geometryD7Chunk029Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk029_rows01, geometryD7Chunk029_rows02, geometryD7Chunk029_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_misc : geometryD7Chunk030Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_vertices01 : sliceAll geometryD7Chunk030Packet.geometry.vertices (geometryD7Chunk030Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_vertices02 : sliceAll geometryD7Chunk030Packet.geometry.vertices (geometryD7Chunk030Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_vertices03 : sliceAll geometryD7Chunk030Packet.geometry.vertices (geometryD7Chunk030Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_vertices_all : sliceLedger geometryD7Chunk030Packet.geometry.vertices (geometryD7Chunk030Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk030_vertices01, geometryD7Chunk030_vertices02, geometryD7Chunk030_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_planes01 : sliceAll geometryD7Chunk030Packet.geometry.planes (fun G => G.check geometryD7Chunk030Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_planes02 : sliceAll geometryD7Chunk030Packet.geometry.planes (fun G => G.check geometryD7Chunk030Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_planes03 : sliceAll geometryD7Chunk030Packet.geometry.planes (fun G => G.check geometryD7Chunk030Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_planes04 : sliceAll geometryD7Chunk030Packet.geometry.planes (fun G => G.check geometryD7Chunk030Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_planes_all : sliceLedger geometryD7Chunk030Packet.geometry.planes (fun G => G.check geometryD7Chunk030Packet.geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk030_planes01, geometryD7Chunk030_planes02, geometryD7Chunk030_planes03, geometryD7Chunk030_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_pairs01 : sliceAll (List.range geometryD7Chunk030Packet.geometry.faces.length) geometryD7Chunk030Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_pairs02 : sliceAll (List.range geometryD7Chunk030Packet.geometry.faces.length) geometryD7Chunk030Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_pairs03 : sliceAll (List.range geometryD7Chunk030Packet.geometry.faces.length) geometryD7Chunk030Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_pairs_all : sliceLedger (List.range geometryD7Chunk030Packet.geometry.faces.length) geometryD7Chunk030Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk030_pairs01, geometryD7Chunk030_pairs02, geometryD7Chunk030_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_rows01 : sliceAll (List.finRange geometryD7Chunk030Packet.masses.length) (geometryD7Chunk030Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_rows02 : sliceAll (List.finRange geometryD7Chunk030Packet.masses.length) (geometryD7Chunk030Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_rows03 : sliceAll (List.finRange geometryD7Chunk030Packet.masses.length) (geometryD7Chunk030Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_rows04 : sliceAll (List.finRange geometryD7Chunk030Packet.masses.length) (geometryD7Chunk030Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk030_rows_all : sliceLedger (List.finRange geometryD7Chunk030Packet.masses.length) (geometryD7Chunk030Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk030_rows01, geometryD7Chunk030_rows02, geometryD7Chunk030_rows03, geometryD7Chunk030_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_misc : geometryD7Chunk026Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_vertices01 : sliceAll geometryD7Chunk026Packet.geometry.vertices (geometryD7Chunk026Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_vertices02 : sliceAll geometryD7Chunk026Packet.geometry.vertices (geometryD7Chunk026Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_vertices03 : sliceAll geometryD7Chunk026Packet.geometry.vertices (geometryD7Chunk026Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_vertices_all : sliceLedger geometryD7Chunk026Packet.geometry.vertices (geometryD7Chunk026Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk026_vertices01, geometryD7Chunk026_vertices02, geometryD7Chunk026_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_planes01 : sliceAll geometryD7Chunk026Packet.geometry.planes (fun G => G.check geometryD7Chunk026Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_planes02 : sliceAll geometryD7Chunk026Packet.geometry.planes (fun G => G.check geometryD7Chunk026Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_planes03 : sliceAll geometryD7Chunk026Packet.geometry.planes (fun G => G.check geometryD7Chunk026Packet.geometry) 8 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_planes_all : sliceLedger geometryD7Chunk026Packet.geometry.planes (fun G => G.check geometryD7Chunk026Packet.geometry) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk026_planes01, geometryD7Chunk026_planes02, geometryD7Chunk026_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_pairs01 : sliceAll (List.range geometryD7Chunk026Packet.geometry.faces.length) geometryD7Chunk026Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_pairs02 : sliceAll (List.range geometryD7Chunk026Packet.geometry.faces.length) geometryD7Chunk026Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_pairs03 : sliceAll (List.range geometryD7Chunk026Packet.geometry.faces.length) geometryD7Chunk026Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_pairs04 : sliceAll (List.range geometryD7Chunk026Packet.geometry.faces.length) geometryD7Chunk026Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_pairs_all : sliceLedger (List.range geometryD7Chunk026Packet.geometry.faces.length) geometryD7Chunk026Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk026_pairs01, geometryD7Chunk026_pairs02, geometryD7Chunk026_pairs03, geometryD7Chunk026_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_rows01 : sliceAll (List.finRange geometryD7Chunk026Packet.masses.length) (geometryD7Chunk026Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_rows02 : sliceAll (List.finRange geometryD7Chunk026Packet.masses.length) (geometryD7Chunk026Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_rows03 : sliceAll (List.finRange geometryD7Chunk026Packet.masses.length) (geometryD7Chunk026Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_rows04 : sliceAll (List.finRange geometryD7Chunk026Packet.masses.length) (geometryD7Chunk026Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_rows05 : sliceAll (List.finRange geometryD7Chunk026Packet.masses.length) (geometryD7Chunk026Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk026_rows_all : sliceLedger (List.finRange geometryD7Chunk026Packet.masses.length) (geometryD7Chunk026Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk026_rows01, geometryD7Chunk026_rows02, geometryD7Chunk026_rows03, geometryD7Chunk026_rows04, geometryD7Chunk026_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_misc : geometryD7Chunk032Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_vertices01 : sliceAll geometryD7Chunk032Packet.geometry.vertices (geometryD7Chunk032Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_vertices02 : sliceAll geometryD7Chunk032Packet.geometry.vertices (geometryD7Chunk032Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_vertices03 : sliceAll geometryD7Chunk032Packet.geometry.vertices (geometryD7Chunk032Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_vertices_all : sliceLedger geometryD7Chunk032Packet.geometry.vertices (geometryD7Chunk032Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk032_vertices01, geometryD7Chunk032_vertices02, geometryD7Chunk032_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_planes01 : sliceAll geometryD7Chunk032Packet.geometry.planes (fun G => G.check geometryD7Chunk032Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_planes02 : sliceAll geometryD7Chunk032Packet.geometry.planes (fun G => G.check geometryD7Chunk032Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_planes03 : sliceAll geometryD7Chunk032Packet.geometry.planes (fun G => G.check geometryD7Chunk032Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_planes04 : sliceAll geometryD7Chunk032Packet.geometry.planes (fun G => G.check geometryD7Chunk032Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_planes05 : sliceAll geometryD7Chunk032Packet.geometry.planes (fun G => G.check geometryD7Chunk032Packet.geometry) 16 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_planes_all : sliceLedger geometryD7Chunk032Packet.geometry.planes (fun G => G.check geometryD7Chunk032Packet.geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk032_planes01, geometryD7Chunk032_planes02, geometryD7Chunk032_planes03, geometryD7Chunk032_planes04, geometryD7Chunk032_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_pairs01 : sliceAll (List.range geometryD7Chunk032Packet.geometry.faces.length) geometryD7Chunk032Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_pairs02 : sliceAll (List.range geometryD7Chunk032Packet.geometry.faces.length) geometryD7Chunk032Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_pairs03 : sliceAll (List.range geometryD7Chunk032Packet.geometry.faces.length) geometryD7Chunk032Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_pairs04 : sliceAll (List.range geometryD7Chunk032Packet.geometry.faces.length) geometryD7Chunk032Packet.pairTests 15 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_pairs_all : sliceLedger (List.range geometryD7Chunk032Packet.geometry.faces.length) geometryD7Chunk032Packet.pairTests 0 [5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk032_pairs01, geometryD7Chunk032_pairs02, geometryD7Chunk032_pairs03, geometryD7Chunk032_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_rows01 : sliceAll (List.finRange geometryD7Chunk032Packet.masses.length) (geometryD7Chunk032Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_rows02 : sliceAll (List.finRange geometryD7Chunk032Packet.masses.length) (geometryD7Chunk032Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_rows03 : sliceAll (List.finRange geometryD7Chunk032Packet.masses.length) (geometryD7Chunk032Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_rows04 : sliceAll (List.finRange geometryD7Chunk032Packet.masses.length) (geometryD7Chunk032Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk032_rows_all : sliceLedger (List.finRange geometryD7Chunk032Packet.masses.length) (geometryD7Chunk032Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk032_rows01, geometryD7Chunk032_rows02, geometryD7Chunk032_rows03, geometryD7Chunk032_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_misc : geometryD7Chunk035Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_vertices01 : sliceAll geometryD7Chunk035Packet.geometry.vertices (geometryD7Chunk035Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_vertices02 : sliceAll geometryD7Chunk035Packet.geometry.vertices (geometryD7Chunk035Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_vertices03 : sliceAll geometryD7Chunk035Packet.geometry.vertices (geometryD7Chunk035Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_vertices_all : sliceLedger geometryD7Chunk035Packet.geometry.vertices (geometryD7Chunk035Packet.vertexTest compactGrid) 0 [7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk035_vertices01, geometryD7Chunk035_vertices02, geometryD7Chunk035_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_planes01 : sliceAll geometryD7Chunk035Packet.geometry.planes (fun G => G.check geometryD7Chunk035Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_planes02 : sliceAll geometryD7Chunk035Packet.geometry.planes (fun G => G.check geometryD7Chunk035Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_planes03 : sliceAll geometryD7Chunk035Packet.geometry.planes (fun G => G.check geometryD7Chunk035Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_planes04 : sliceAll geometryD7Chunk035Packet.geometry.planes (fun G => G.check geometryD7Chunk035Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_planes05 : sliceAll geometryD7Chunk035Packet.geometry.planes (fun G => G.check geometryD7Chunk035Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_planes06 : sliceAll geometryD7Chunk035Packet.geometry.planes (fun G => G.check geometryD7Chunk035Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_planes07 : sliceAll geometryD7Chunk035Packet.geometry.planes (fun G => G.check geometryD7Chunk035Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_planes08 : sliceAll geometryD7Chunk035Packet.geometry.planes (fun G => G.check geometryD7Chunk035Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_planes09 : sliceAll geometryD7Chunk035Packet.geometry.planes (fun G => G.check geometryD7Chunk035Packet.geometry) 32 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_planes_all : sliceLedger geometryD7Chunk035Packet.geometry.planes (fun G => G.check geometryD7Chunk035Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk035_planes01, geometryD7Chunk035_planes02, geometryD7Chunk035_planes03, geometryD7Chunk035_planes04, geometryD7Chunk035_planes05, geometryD7Chunk035_planes06, geometryD7Chunk035_planes07, geometryD7Chunk035_planes08, geometryD7Chunk035_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_pairs01 : sliceAll (List.range geometryD7Chunk035Packet.geometry.faces.length) geometryD7Chunk035Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_pairs02 : sliceAll (List.range geometryD7Chunk035Packet.geometry.faces.length) geometryD7Chunk035Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_pairs03 : sliceAll (List.range geometryD7Chunk035Packet.geometry.faces.length) geometryD7Chunk035Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_pairs04 : sliceAll (List.range geometryD7Chunk035Packet.geometry.faces.length) geometryD7Chunk035Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_pairs05 : sliceAll (List.range geometryD7Chunk035Packet.geometry.faces.length) geometryD7Chunk035Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_pairs06 : sliceAll (List.range geometryD7Chunk035Packet.geometry.faces.length) geometryD7Chunk035Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_pairs07 : sliceAll (List.range geometryD7Chunk035Packet.geometry.faces.length) geometryD7Chunk035Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_pairs_all : sliceLedger (List.range geometryD7Chunk035Packet.geometry.faces.length) geometryD7Chunk035Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk035_pairs01, geometryD7Chunk035_pairs02, geometryD7Chunk035_pairs03, geometryD7Chunk035_pairs04, geometryD7Chunk035_pairs05, geometryD7Chunk035_pairs06, geometryD7Chunk035_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_rows01 : sliceAll (List.finRange geometryD7Chunk035Packet.masses.length) (geometryD7Chunk035Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_rows02 : sliceAll (List.finRange geometryD7Chunk035Packet.masses.length) (geometryD7Chunk035Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_rows03 : sliceAll (List.finRange geometryD7Chunk035Packet.masses.length) (geometryD7Chunk035Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_rows04 : sliceAll (List.finRange geometryD7Chunk035Packet.masses.length) (geometryD7Chunk035Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_rows05 : sliceAll (List.finRange geometryD7Chunk035Packet.masses.length) (geometryD7Chunk035Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_rows06 : sliceAll (List.finRange geometryD7Chunk035Packet.masses.length) (geometryD7Chunk035Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_rows07 : sliceAll (List.finRange geometryD7Chunk035Packet.masses.length) (geometryD7Chunk035Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_rows08 : sliceAll (List.finRange geometryD7Chunk035Packet.masses.length) (geometryD7Chunk035Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_rows09 : sliceAll (List.finRange geometryD7Chunk035Packet.masses.length) (geometryD7Chunk035Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk035_rows_all : sliceLedger (List.finRange geometryD7Chunk035Packet.masses.length) (geometryD7Chunk035Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk035_rows01, geometryD7Chunk035_rows02, geometryD7Chunk035_rows03, geometryD7Chunk035_rows04, geometryD7Chunk035_rows05, geometryD7Chunk035_rows06, geometryD7Chunk035_rows07, geometryD7Chunk035_rows08, geometryD7Chunk035_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_misc : geometryD7Chunk037Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_vertices01 : sliceAll geometryD7Chunk037Packet.geometry.vertices (geometryD7Chunk037Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_vertices02 : sliceAll geometryD7Chunk037Packet.geometry.vertices (geometryD7Chunk037Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_vertices_all : sliceLedger geometryD7Chunk037Packet.geometry.vertices (geometryD7Chunk037Packet.vertexTest compactGrid) 0 [7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk037_vertices01, geometryD7Chunk037_vertices02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_planes01 : sliceAll geometryD7Chunk037Packet.geometry.planes (fun G => G.check geometryD7Chunk037Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_planes02 : sliceAll geometryD7Chunk037Packet.geometry.planes (fun G => G.check geometryD7Chunk037Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_planes_all : sliceLedger geometryD7Chunk037Packet.geometry.planes (fun G => G.check geometryD7Chunk037Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk037_planes01, geometryD7Chunk037_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_pairs01 : sliceAll (List.range geometryD7Chunk037Packet.geometry.faces.length) geometryD7Chunk037Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_pairs02 : sliceAll (List.range geometryD7Chunk037Packet.geometry.faces.length) geometryD7Chunk037Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_pairs03 : sliceAll (List.range geometryD7Chunk037Packet.geometry.faces.length) geometryD7Chunk037Packet.pairTests 10 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_pairs_all : sliceLedger (List.range geometryD7Chunk037Packet.geometry.faces.length) geometryD7Chunk037Packet.pairTests 0 [5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk037_pairs01, geometryD7Chunk037_pairs02, geometryD7Chunk037_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_rows01 : sliceAll (List.finRange geometryD7Chunk037Packet.masses.length) (geometryD7Chunk037Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_rows02 : sliceAll (List.finRange geometryD7Chunk037Packet.masses.length) (geometryD7Chunk037Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_rows03 : sliceAll (List.finRange geometryD7Chunk037Packet.masses.length) (geometryD7Chunk037Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk037_rows_all : sliceLedger (List.finRange geometryD7Chunk037Packet.masses.length) (geometryD7Chunk037Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk037_rows01, geometryD7Chunk037_rows02, geometryD7Chunk037_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_misc : geometryD7Chunk036Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_vertices01 : sliceAll geometryD7Chunk036Packet.geometry.vertices (geometryD7Chunk036Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_vertices02 : sliceAll geometryD7Chunk036Packet.geometry.vertices (geometryD7Chunk036Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_vertices03 : sliceAll geometryD7Chunk036Packet.geometry.vertices (geometryD7Chunk036Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_vertices_all : sliceLedger geometryD7Chunk036Packet.geometry.vertices (geometryD7Chunk036Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk036_vertices01, geometryD7Chunk036_vertices02, geometryD7Chunk036_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_planes01 : sliceAll geometryD7Chunk036Packet.geometry.planes (fun G => G.check geometryD7Chunk036Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_planes02 : sliceAll geometryD7Chunk036Packet.geometry.planes (fun G => G.check geometryD7Chunk036Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_planes03 : sliceAll geometryD7Chunk036Packet.geometry.planes (fun G => G.check geometryD7Chunk036Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_planes_all : sliceLedger geometryD7Chunk036Packet.geometry.planes (fun G => G.check geometryD7Chunk036Packet.geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk036_planes01, geometryD7Chunk036_planes02, geometryD7Chunk036_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_pairs01 : sliceAll (List.range geometryD7Chunk036Packet.geometry.faces.length) geometryD7Chunk036Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_pairs02 : sliceAll (List.range geometryD7Chunk036Packet.geometry.faces.length) geometryD7Chunk036Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_pairs03 : sliceAll (List.range geometryD7Chunk036Packet.geometry.faces.length) geometryD7Chunk036Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_pairs04 : sliceAll (List.range geometryD7Chunk036Packet.geometry.faces.length) geometryD7Chunk036Packet.pairTests 15 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_pairs_all : sliceLedger (List.range geometryD7Chunk036Packet.geometry.faces.length) geometryD7Chunk036Packet.pairTests 0 [5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk036_pairs01, geometryD7Chunk036_pairs02, geometryD7Chunk036_pairs03, geometryD7Chunk036_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_rows01 : sliceAll (List.finRange geometryD7Chunk036Packet.masses.length) (geometryD7Chunk036Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_rows02 : sliceAll (List.finRange geometryD7Chunk036Packet.masses.length) (geometryD7Chunk036Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_rows03 : sliceAll (List.finRange geometryD7Chunk036Packet.masses.length) (geometryD7Chunk036Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_rows04 : sliceAll (List.finRange geometryD7Chunk036Packet.masses.length) (geometryD7Chunk036Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_rows05 : sliceAll (List.finRange geometryD7Chunk036Packet.masses.length) (geometryD7Chunk036Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk036_rows_all : sliceLedger (List.finRange geometryD7Chunk036Packet.masses.length) (geometryD7Chunk036Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk036_rows01, geometryD7Chunk036_rows02, geometryD7Chunk036_rows03, geometryD7Chunk036_rows04, geometryD7Chunk036_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_misc : geometryD7Chunk039Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_vertices01 : sliceAll geometryD7Chunk039Packet.geometry.vertices (geometryD7Chunk039Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_vertices02 : sliceAll geometryD7Chunk039Packet.geometry.vertices (geometryD7Chunk039Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_vertices03 : sliceAll geometryD7Chunk039Packet.geometry.vertices (geometryD7Chunk039Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_vertices_all : sliceLedger geometryD7Chunk039Packet.geometry.vertices (geometryD7Chunk039Packet.vertexTest compactGrid) 0 [7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk039_vertices01, geometryD7Chunk039_vertices02, geometryD7Chunk039_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_planes01 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_planes02 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_planes03 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_planes04 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_planes05 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_planes06 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_planes07 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_planes08 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_planes09 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_planes10 : sliceAll geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 36 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_planes_all : sliceLedger geometryD7Chunk039Packet.geometry.planes (fun G => G.check geometryD7Chunk039Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk039_planes01, geometryD7Chunk039_planes02, geometryD7Chunk039_planes03, geometryD7Chunk039_planes04, geometryD7Chunk039_planes05, geometryD7Chunk039_planes06, geometryD7Chunk039_planes07, geometryD7Chunk039_planes08, geometryD7Chunk039_planes09, geometryD7Chunk039_planes10] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_pairs01 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_pairs02 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_pairs03 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_pairs04 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_pairs05 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_pairs06 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_pairs07 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_pairs08 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_pairs09 : sliceAll (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 40 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_pairs_all : sliceLedger (List.range geometryD7Chunk039Packet.geometry.faces.length) geometryD7Chunk039Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk039_pairs01, geometryD7Chunk039_pairs02, geometryD7Chunk039_pairs03, geometryD7Chunk039_pairs04, geometryD7Chunk039_pairs05, geometryD7Chunk039_pairs06, geometryD7Chunk039_pairs07, geometryD7Chunk039_pairs08, geometryD7Chunk039_pairs09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_rows01 : sliceAll (List.finRange geometryD7Chunk039Packet.masses.length) (geometryD7Chunk039Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_rows02 : sliceAll (List.finRange geometryD7Chunk039Packet.masses.length) (geometryD7Chunk039Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_rows03 : sliceAll (List.finRange geometryD7Chunk039Packet.masses.length) (geometryD7Chunk039Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_rows04 : sliceAll (List.finRange geometryD7Chunk039Packet.masses.length) (geometryD7Chunk039Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_rows05 : sliceAll (List.finRange geometryD7Chunk039Packet.masses.length) (geometryD7Chunk039Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_rows06 : sliceAll (List.finRange geometryD7Chunk039Packet.masses.length) (geometryD7Chunk039Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_rows07 : sliceAll (List.finRange geometryD7Chunk039Packet.masses.length) (geometryD7Chunk039Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_rows08 : sliceAll (List.finRange geometryD7Chunk039Packet.masses.length) (geometryD7Chunk039Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_rows09 : sliceAll (List.finRange geometryD7Chunk039Packet.masses.length) (geometryD7Chunk039Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_rows10 : sliceAll (List.finRange geometryD7Chunk039Packet.masses.length) (geometryD7Chunk039Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_rows11 : sliceAll (List.finRange geometryD7Chunk039Packet.masses.length) (geometryD7Chunk039Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk039_rows_all : sliceLedger (List.finRange geometryD7Chunk039Packet.masses.length) (geometryD7Chunk039Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk039_rows01, geometryD7Chunk039_rows02, geometryD7Chunk039_rows03, geometryD7Chunk039_rows04, geometryD7Chunk039_rows05, geometryD7Chunk039_rows06, geometryD7Chunk039_rows07, geometryD7Chunk039_rows08, geometryD7Chunk039_rows09, geometryD7Chunk039_rows10, geometryD7Chunk039_rows11] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_misc : geometryD7Chunk040Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_vertices01 : sliceAll geometryD7Chunk040Packet.geometry.vertices (geometryD7Chunk040Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_vertices02 : sliceAll geometryD7Chunk040Packet.geometry.vertices (geometryD7Chunk040Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_vertices03 : sliceAll geometryD7Chunk040Packet.geometry.vertices (geometryD7Chunk040Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_vertices_all : sliceLedger geometryD7Chunk040Packet.geometry.vertices (geometryD7Chunk040Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk040_vertices01, geometryD7Chunk040_vertices02, geometryD7Chunk040_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_planes01 : sliceAll geometryD7Chunk040Packet.geometry.planes (fun G => G.check geometryD7Chunk040Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_planes02 : sliceAll geometryD7Chunk040Packet.geometry.planes (fun G => G.check geometryD7Chunk040Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_planes03 : sliceAll geometryD7Chunk040Packet.geometry.planes (fun G => G.check geometryD7Chunk040Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_planes04 : sliceAll geometryD7Chunk040Packet.geometry.planes (fun G => G.check geometryD7Chunk040Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_planes_all : sliceLedger geometryD7Chunk040Packet.geometry.planes (fun G => G.check geometryD7Chunk040Packet.geometry) 0 [4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk040_planes01, geometryD7Chunk040_planes02, geometryD7Chunk040_planes03, geometryD7Chunk040_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_pairs01 : sliceAll (List.range geometryD7Chunk040Packet.geometry.faces.length) geometryD7Chunk040Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_pairs02 : sliceAll (List.range geometryD7Chunk040Packet.geometry.faces.length) geometryD7Chunk040Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_pairs03 : sliceAll (List.range geometryD7Chunk040Packet.geometry.faces.length) geometryD7Chunk040Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_pairs04 : sliceAll (List.range geometryD7Chunk040Packet.geometry.faces.length) geometryD7Chunk040Packet.pairTests 15 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_pairs_all : sliceLedger (List.range geometryD7Chunk040Packet.geometry.faces.length) geometryD7Chunk040Packet.pairTests 0 [5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk040_pairs01, geometryD7Chunk040_pairs02, geometryD7Chunk040_pairs03, geometryD7Chunk040_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_rows01 : sliceAll (List.finRange geometryD7Chunk040Packet.masses.length) (geometryD7Chunk040Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_rows02 : sliceAll (List.finRange geometryD7Chunk040Packet.masses.length) (geometryD7Chunk040Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_rows03 : sliceAll (List.finRange geometryD7Chunk040Packet.masses.length) (geometryD7Chunk040Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_rows04 : sliceAll (List.finRange geometryD7Chunk040Packet.masses.length) (geometryD7Chunk040Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_rows05 : sliceAll (List.finRange geometryD7Chunk040Packet.masses.length) (geometryD7Chunk040Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk040_rows_all : sliceLedger (List.finRange geometryD7Chunk040Packet.masses.length) (geometryD7Chunk040Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk040_rows01, geometryD7Chunk040_rows02, geometryD7Chunk040_rows03, geometryD7Chunk040_rows04, geometryD7Chunk040_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_misc : geometryD7Chunk042Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_vertices01 : sliceAll geometryD7Chunk042Packet.geometry.vertices (geometryD7Chunk042Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_vertices02 : sliceAll geometryD7Chunk042Packet.geometry.vertices (geometryD7Chunk042Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_vertices03 : sliceAll geometryD7Chunk042Packet.geometry.vertices (geometryD7Chunk042Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_vertices04 : sliceAll geometryD7Chunk042Packet.geometry.vertices (geometryD7Chunk042Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_vertices_all : sliceLedger geometryD7Chunk042Packet.geometry.vertices (geometryD7Chunk042Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk042_vertices01, geometryD7Chunk042_vertices02, geometryD7Chunk042_vertices03, geometryD7Chunk042_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_planes01 : sliceAll geometryD7Chunk042Packet.geometry.planes (fun G => G.check geometryD7Chunk042Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_planes02 : sliceAll geometryD7Chunk042Packet.geometry.planes (fun G => G.check geometryD7Chunk042Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_planes03 : sliceAll geometryD7Chunk042Packet.geometry.planes (fun G => G.check geometryD7Chunk042Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_planes04 : sliceAll geometryD7Chunk042Packet.geometry.planes (fun G => G.check geometryD7Chunk042Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_planes05 : sliceAll geometryD7Chunk042Packet.geometry.planes (fun G => G.check geometryD7Chunk042Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_planes06 : sliceAll geometryD7Chunk042Packet.geometry.planes (fun G => G.check geometryD7Chunk042Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_planes07 : sliceAll geometryD7Chunk042Packet.geometry.planes (fun G => G.check geometryD7Chunk042Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_planes08 : sliceAll geometryD7Chunk042Packet.geometry.planes (fun G => G.check geometryD7Chunk042Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_planes09 : sliceAll geometryD7Chunk042Packet.geometry.planes (fun G => G.check geometryD7Chunk042Packet.geometry) 32 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_planes_all : sliceLedger geometryD7Chunk042Packet.geometry.planes (fun G => G.check geometryD7Chunk042Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk042_planes01, geometryD7Chunk042_planes02, geometryD7Chunk042_planes03, geometryD7Chunk042_planes04, geometryD7Chunk042_planes05, geometryD7Chunk042_planes06, geometryD7Chunk042_planes07, geometryD7Chunk042_planes08, geometryD7Chunk042_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_pairs01 : sliceAll (List.range geometryD7Chunk042Packet.geometry.faces.length) geometryD7Chunk042Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_pairs02 : sliceAll (List.range geometryD7Chunk042Packet.geometry.faces.length) geometryD7Chunk042Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_pairs03 : sliceAll (List.range geometryD7Chunk042Packet.geometry.faces.length) geometryD7Chunk042Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_pairs04 : sliceAll (List.range geometryD7Chunk042Packet.geometry.faces.length) geometryD7Chunk042Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_pairs05 : sliceAll (List.range geometryD7Chunk042Packet.geometry.faces.length) geometryD7Chunk042Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_pairs06 : sliceAll (List.range geometryD7Chunk042Packet.geometry.faces.length) geometryD7Chunk042Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_pairs07 : sliceAll (List.range geometryD7Chunk042Packet.geometry.faces.length) geometryD7Chunk042Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_pairs08 : sliceAll (List.range geometryD7Chunk042Packet.geometry.faces.length) geometryD7Chunk042Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_pairs09 : sliceAll (List.range geometryD7Chunk042Packet.geometry.faces.length) geometryD7Chunk042Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_pairs10 : sliceAll (List.range geometryD7Chunk042Packet.geometry.faces.length) geometryD7Chunk042Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_pairs11 : sliceAll (List.range geometryD7Chunk042Packet.geometry.faces.length) geometryD7Chunk042Packet.pairTests 50 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_pairs_all : sliceLedger (List.range geometryD7Chunk042Packet.geometry.faces.length) geometryD7Chunk042Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk042_pairs01, geometryD7Chunk042_pairs02, geometryD7Chunk042_pairs03, geometryD7Chunk042_pairs04, geometryD7Chunk042_pairs05, geometryD7Chunk042_pairs06, geometryD7Chunk042_pairs07, geometryD7Chunk042_pairs08, geometryD7Chunk042_pairs09, geometryD7Chunk042_pairs10, geometryD7Chunk042_pairs11] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows01 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows02 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows03 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows04 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows05 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows06 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows07 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows08 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows09 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows10 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows11 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows12 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows13 : sliceAll (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk042_rows_all : sliceLedger (List.finRange geometryD7Chunk042Packet.masses.length) (geometryD7Chunk042Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk042_rows01, geometryD7Chunk042_rows02, geometryD7Chunk042_rows03, geometryD7Chunk042_rows04, geometryD7Chunk042_rows05, geometryD7Chunk042_rows06, geometryD7Chunk042_rows07, geometryD7Chunk042_rows08, geometryD7Chunk042_rows09, geometryD7Chunk042_rows10, geometryD7Chunk042_rows11, geometryD7Chunk042_rows12, geometryD7Chunk042_rows13] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_misc : geometryD7Chunk043Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_vertices01 : sliceAll geometryD7Chunk043Packet.geometry.vertices (geometryD7Chunk043Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_vertices02 : sliceAll geometryD7Chunk043Packet.geometry.vertices (geometryD7Chunk043Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_vertices03 : sliceAll geometryD7Chunk043Packet.geometry.vertices (geometryD7Chunk043Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_vertices_all : sliceLedger geometryD7Chunk043Packet.geometry.vertices (geometryD7Chunk043Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk043_vertices01, geometryD7Chunk043_vertices02, geometryD7Chunk043_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_planes01 : sliceAll geometryD7Chunk043Packet.geometry.planes (fun G => G.check geometryD7Chunk043Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_planes02 : sliceAll geometryD7Chunk043Packet.geometry.planes (fun G => G.check geometryD7Chunk043Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_planes03 : sliceAll geometryD7Chunk043Packet.geometry.planes (fun G => G.check geometryD7Chunk043Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_planes04 : sliceAll geometryD7Chunk043Packet.geometry.planes (fun G => G.check geometryD7Chunk043Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_planes_all : sliceLedger geometryD7Chunk043Packet.geometry.planes (fun G => G.check geometryD7Chunk043Packet.geometry) 0 [4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk043_planes01, geometryD7Chunk043_planes02, geometryD7Chunk043_planes03, geometryD7Chunk043_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_pairs01 : sliceAll (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_pairs02 : sliceAll (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_pairs03 : sliceAll (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_pairs04 : sliceAll (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_pairs05 : sliceAll (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_pairs06 : sliceAll (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_pairs_all : sliceLedger (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk043_pairs01, geometryD7Chunk043_pairs02, geometryD7Chunk043_pairs03, geometryD7Chunk043_pairs04, geometryD7Chunk043_pairs05, geometryD7Chunk043_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_rows01 : sliceAll (List.finRange geometryD7Chunk043Packet.masses.length) (geometryD7Chunk043Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_rows02 : sliceAll (List.finRange geometryD7Chunk043Packet.masses.length) (geometryD7Chunk043Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_rows03 : sliceAll (List.finRange geometryD7Chunk043Packet.masses.length) (geometryD7Chunk043Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_rows04 : sliceAll (List.finRange geometryD7Chunk043Packet.masses.length) (geometryD7Chunk043Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_rows05 : sliceAll (List.finRange geometryD7Chunk043Packet.masses.length) (geometryD7Chunk043Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_rows06 : sliceAll (List.finRange geometryD7Chunk043Packet.masses.length) (geometryD7Chunk043Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_rows07 : sliceAll (List.finRange geometryD7Chunk043Packet.masses.length) (geometryD7Chunk043Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_rows08 : sliceAll (List.finRange geometryD7Chunk043Packet.masses.length) (geometryD7Chunk043Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk043_rows_all : sliceLedger (List.finRange geometryD7Chunk043Packet.masses.length) (geometryD7Chunk043Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk043_rows01, geometryD7Chunk043_rows02, geometryD7Chunk043_rows03, geometryD7Chunk043_rows04, geometryD7Chunk043_rows05, geometryD7Chunk043_rows06, geometryD7Chunk043_rows07, geometryD7Chunk043_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_misc : geometryD7Chunk044Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_vertices01 : sliceAll geometryD7Chunk044Packet.geometry.vertices (geometryD7Chunk044Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_vertices02 : sliceAll geometryD7Chunk044Packet.geometry.vertices (geometryD7Chunk044Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_vertices03 : sliceAll geometryD7Chunk044Packet.geometry.vertices (geometryD7Chunk044Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_vertices_all : sliceLedger geometryD7Chunk044Packet.geometry.vertices (geometryD7Chunk044Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk044_vertices01, geometryD7Chunk044_vertices02, geometryD7Chunk044_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_planes01 : sliceAll geometryD7Chunk044Packet.geometry.planes (fun G => G.check geometryD7Chunk044Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_planes02 : sliceAll geometryD7Chunk044Packet.geometry.planes (fun G => G.check geometryD7Chunk044Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_planes03 : sliceAll geometryD7Chunk044Packet.geometry.planes (fun G => G.check geometryD7Chunk044Packet.geometry) 8 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_planes_all : sliceLedger geometryD7Chunk044Packet.geometry.planes (fun G => G.check geometryD7Chunk044Packet.geometry) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk044_planes01, geometryD7Chunk044_planes02, geometryD7Chunk044_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_pairs01 : sliceAll (List.range geometryD7Chunk044Packet.geometry.faces.length) geometryD7Chunk044Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_pairs02 : sliceAll (List.range geometryD7Chunk044Packet.geometry.faces.length) geometryD7Chunk044Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_pairs03 : sliceAll (List.range geometryD7Chunk044Packet.geometry.faces.length) geometryD7Chunk044Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_pairs_all : sliceLedger (List.range geometryD7Chunk044Packet.geometry.faces.length) geometryD7Chunk044Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk044_pairs01, geometryD7Chunk044_pairs02, geometryD7Chunk044_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_rows01 : sliceAll (List.finRange geometryD7Chunk044Packet.masses.length) (geometryD7Chunk044Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_rows02 : sliceAll (List.finRange geometryD7Chunk044Packet.masses.length) (geometryD7Chunk044Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_rows03 : sliceAll (List.finRange geometryD7Chunk044Packet.masses.length) (geometryD7Chunk044Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_rows04 : sliceAll (List.finRange geometryD7Chunk044Packet.masses.length) (geometryD7Chunk044Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk044_rows_all : sliceLedger (List.finRange geometryD7Chunk044Packet.masses.length) (geometryD7Chunk044Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk044_rows01, geometryD7Chunk044_rows02, geometryD7Chunk044_rows03, geometryD7Chunk044_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_misc : geometryD7Chunk041Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_vertices01 : sliceAll geometryD7Chunk041Packet.geometry.vertices (geometryD7Chunk041Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_vertices02 : sliceAll geometryD7Chunk041Packet.geometry.vertices (geometryD7Chunk041Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_vertices_all : sliceLedger geometryD7Chunk041Packet.geometry.vertices (geometryD7Chunk041Packet.vertexTest compactGrid) 0 [7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk041_vertices01, geometryD7Chunk041_vertices02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_planes01 : sliceAll geometryD7Chunk041Packet.geometry.planes (fun G => G.check geometryD7Chunk041Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_planes02 : sliceAll geometryD7Chunk041Packet.geometry.planes (fun G => G.check geometryD7Chunk041Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_planes03 : sliceAll geometryD7Chunk041Packet.geometry.planes (fun G => G.check geometryD7Chunk041Packet.geometry) 8 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_planes_all : sliceLedger geometryD7Chunk041Packet.geometry.planes (fun G => G.check geometryD7Chunk041Packet.geometry) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk041_planes01, geometryD7Chunk041_planes02, geometryD7Chunk041_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_pairs01 : sliceAll (List.range geometryD7Chunk041Packet.geometry.faces.length) geometryD7Chunk041Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_pairs02 : sliceAll (List.range geometryD7Chunk041Packet.geometry.faces.length) geometryD7Chunk041Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_pairs03 : sliceAll (List.range geometryD7Chunk041Packet.geometry.faces.length) geometryD7Chunk041Packet.pairTests 10 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_pairs_all : sliceLedger (List.range geometryD7Chunk041Packet.geometry.faces.length) geometryD7Chunk041Packet.pairTests 0 [5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk041_pairs01, geometryD7Chunk041_pairs02, geometryD7Chunk041_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_rows01 : sliceAll (List.finRange geometryD7Chunk041Packet.masses.length) (geometryD7Chunk041Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_rows02 : sliceAll (List.finRange geometryD7Chunk041Packet.masses.length) (geometryD7Chunk041Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_rows03 : sliceAll (List.finRange geometryD7Chunk041Packet.masses.length) (geometryD7Chunk041Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk041_rows_all : sliceLedger (List.finRange geometryD7Chunk041Packet.masses.length) (geometryD7Chunk041Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk041_rows01, geometryD7Chunk041_rows02, geometryD7Chunk041_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_misc : geometryD7Chunk047Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_vertices01 : sliceAll geometryD7Chunk047Packet.geometry.vertices (geometryD7Chunk047Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_vertices02 : sliceAll geometryD7Chunk047Packet.geometry.vertices (geometryD7Chunk047Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_vertices03 : sliceAll geometryD7Chunk047Packet.geometry.vertices (geometryD7Chunk047Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_vertices_all : sliceLedger geometryD7Chunk047Packet.geometry.vertices (geometryD7Chunk047Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk047_vertices01, geometryD7Chunk047_vertices02, geometryD7Chunk047_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_planes01 : sliceAll geometryD7Chunk047Packet.geometry.planes (fun G => G.check geometryD7Chunk047Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_planes02 : sliceAll geometryD7Chunk047Packet.geometry.planes (fun G => G.check geometryD7Chunk047Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_planes03 : sliceAll geometryD7Chunk047Packet.geometry.planes (fun G => G.check geometryD7Chunk047Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_planes_all : sliceLedger geometryD7Chunk047Packet.geometry.planes (fun G => G.check geometryD7Chunk047Packet.geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk047_planes01, geometryD7Chunk047_planes02, geometryD7Chunk047_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_pairs01 : sliceAll (List.range geometryD7Chunk047Packet.geometry.faces.length) geometryD7Chunk047Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_pairs02 : sliceAll (List.range geometryD7Chunk047Packet.geometry.faces.length) geometryD7Chunk047Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_pairs03 : sliceAll (List.range geometryD7Chunk047Packet.geometry.faces.length) geometryD7Chunk047Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_pairs04 : sliceAll (List.range geometryD7Chunk047Packet.geometry.faces.length) geometryD7Chunk047Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_pairs_all : sliceLedger (List.range geometryD7Chunk047Packet.geometry.faces.length) geometryD7Chunk047Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk047_pairs01, geometryD7Chunk047_pairs02, geometryD7Chunk047_pairs03, geometryD7Chunk047_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_rows01 : sliceAll (List.finRange geometryD7Chunk047Packet.masses.length) (geometryD7Chunk047Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_rows02 : sliceAll (List.finRange geometryD7Chunk047Packet.masses.length) (geometryD7Chunk047Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_rows03 : sliceAll (List.finRange geometryD7Chunk047Packet.masses.length) (geometryD7Chunk047Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_rows04 : sliceAll (List.finRange geometryD7Chunk047Packet.masses.length) (geometryD7Chunk047Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_rows05 : sliceAll (List.finRange geometryD7Chunk047Packet.masses.length) (geometryD7Chunk047Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk047_rows_all : sliceLedger (List.finRange geometryD7Chunk047Packet.masses.length) (geometryD7Chunk047Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk047_rows01, geometryD7Chunk047_rows02, geometryD7Chunk047_rows03, geometryD7Chunk047_rows04, geometryD7Chunk047_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_misc : geometryD7Chunk046Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_vertices01 : sliceAll geometryD7Chunk046Packet.geometry.vertices (geometryD7Chunk046Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_vertices02 : sliceAll geometryD7Chunk046Packet.geometry.vertices (geometryD7Chunk046Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_vertices03 : sliceAll geometryD7Chunk046Packet.geometry.vertices (geometryD7Chunk046Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_vertices_all : sliceLedger geometryD7Chunk046Packet.geometry.vertices (geometryD7Chunk046Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk046_vertices01, geometryD7Chunk046_vertices02, geometryD7Chunk046_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_planes01 : sliceAll geometryD7Chunk046Packet.geometry.planes (fun G => G.check geometryD7Chunk046Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_planes02 : sliceAll geometryD7Chunk046Packet.geometry.planes (fun G => G.check geometryD7Chunk046Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_planes03 : sliceAll geometryD7Chunk046Packet.geometry.planes (fun G => G.check geometryD7Chunk046Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_planes04 : sliceAll geometryD7Chunk046Packet.geometry.planes (fun G => G.check geometryD7Chunk046Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_planes05 : sliceAll geometryD7Chunk046Packet.geometry.planes (fun G => G.check geometryD7Chunk046Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_planes06 : sliceAll geometryD7Chunk046Packet.geometry.planes (fun G => G.check geometryD7Chunk046Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_planes07 : sliceAll geometryD7Chunk046Packet.geometry.planes (fun G => G.check geometryD7Chunk046Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_planes_all : sliceLedger geometryD7Chunk046Packet.geometry.planes (fun G => G.check geometryD7Chunk046Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk046_planes01, geometryD7Chunk046_planes02, geometryD7Chunk046_planes03, geometryD7Chunk046_planes04, geometryD7Chunk046_planes05, geometryD7Chunk046_planes06, geometryD7Chunk046_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_pairs01 : sliceAll (List.range geometryD7Chunk046Packet.geometry.faces.length) geometryD7Chunk046Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_pairs02 : sliceAll (List.range geometryD7Chunk046Packet.geometry.faces.length) geometryD7Chunk046Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_pairs03 : sliceAll (List.range geometryD7Chunk046Packet.geometry.faces.length) geometryD7Chunk046Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_pairs04 : sliceAll (List.range geometryD7Chunk046Packet.geometry.faces.length) geometryD7Chunk046Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_pairs05 : sliceAll (List.range geometryD7Chunk046Packet.geometry.faces.length) geometryD7Chunk046Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_pairs06 : sliceAll (List.range geometryD7Chunk046Packet.geometry.faces.length) geometryD7Chunk046Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_pairs07 : sliceAll (List.range geometryD7Chunk046Packet.geometry.faces.length) geometryD7Chunk046Packet.pairTests 30 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_pairs_all : sliceLedger (List.range geometryD7Chunk046Packet.geometry.faces.length) geometryD7Chunk046Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk046_pairs01, geometryD7Chunk046_pairs02, geometryD7Chunk046_pairs03, geometryD7Chunk046_pairs04, geometryD7Chunk046_pairs05, geometryD7Chunk046_pairs06, geometryD7Chunk046_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_rows01 : sliceAll (List.finRange geometryD7Chunk046Packet.masses.length) (geometryD7Chunk046Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_rows02 : sliceAll (List.finRange geometryD7Chunk046Packet.masses.length) (geometryD7Chunk046Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_rows03 : sliceAll (List.finRange geometryD7Chunk046Packet.masses.length) (geometryD7Chunk046Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_rows04 : sliceAll (List.finRange geometryD7Chunk046Packet.masses.length) (geometryD7Chunk046Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_rows05 : sliceAll (List.finRange geometryD7Chunk046Packet.masses.length) (geometryD7Chunk046Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_rows06 : sliceAll (List.finRange geometryD7Chunk046Packet.masses.length) (geometryD7Chunk046Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_rows07 : sliceAll (List.finRange geometryD7Chunk046Packet.masses.length) (geometryD7Chunk046Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_rows08 : sliceAll (List.finRange geometryD7Chunk046Packet.masses.length) (geometryD7Chunk046Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk046_rows_all : sliceLedger (List.finRange geometryD7Chunk046Packet.masses.length) (geometryD7Chunk046Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk046_rows01, geometryD7Chunk046_rows02, geometryD7Chunk046_rows03, geometryD7Chunk046_rows04, geometryD7Chunk046_rows05, geometryD7Chunk046_rows06, geometryD7Chunk046_rows07, geometryD7Chunk046_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_misc : geometryD7Chunk049Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_vertices01 : sliceAll geometryD7Chunk049Packet.geometry.vertices (geometryD7Chunk049Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_vertices02 : sliceAll geometryD7Chunk049Packet.geometry.vertices (geometryD7Chunk049Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_vertices03 : sliceAll geometryD7Chunk049Packet.geometry.vertices (geometryD7Chunk049Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_vertices04 : sliceAll geometryD7Chunk049Packet.geometry.vertices (geometryD7Chunk049Packet.vertexTest compactGrid) 21 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_vertices_all : sliceLedger geometryD7Chunk049Packet.geometry.vertices (geometryD7Chunk049Packet.vertexTest compactGrid) 0 [7, 7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk049_vertices01, geometryD7Chunk049_vertices02, geometryD7Chunk049_vertices03, geometryD7Chunk049_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes01 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes02 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes03 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes04 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes05 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes06 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes07 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes08 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes09 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes10 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes11 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes12 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes13 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes14 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes15 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes16 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes17 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 64 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes18 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 68 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes19 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 72 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes20 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 76 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes21 : sliceAll geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 80 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_planes_all : sliceLedger geometryD7Chunk049Packet.geometry.planes (fun G => G.check geometryD7Chunk049Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk049_planes01, geometryD7Chunk049_planes02, geometryD7Chunk049_planes03, geometryD7Chunk049_planes04, geometryD7Chunk049_planes05, geometryD7Chunk049_planes06, geometryD7Chunk049_planes07, geometryD7Chunk049_planes08, geometryD7Chunk049_planes09, geometryD7Chunk049_planes10, geometryD7Chunk049_planes11, geometryD7Chunk049_planes12, geometryD7Chunk049_planes13, geometryD7Chunk049_planes14, geometryD7Chunk049_planes15, geometryD7Chunk049_planes16, geometryD7Chunk049_planes17, geometryD7Chunk049_planes18, geometryD7Chunk049_planes19, geometryD7Chunk049_planes20, geometryD7Chunk049_planes21] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs01 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs02 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs03 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs04 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs05 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs06 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs07 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs08 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs09 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs10 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs11 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 50 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs12 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 55 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs13 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 60 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs14 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 65 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs15 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 70 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs16 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 75 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs17 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 80 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs18 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 85 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs19 : sliceAll (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 90 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_pairs_all : sliceLedger (List.range geometryD7Chunk049Packet.geometry.faces.length) geometryD7Chunk049Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk049_pairs01, geometryD7Chunk049_pairs02, geometryD7Chunk049_pairs03, geometryD7Chunk049_pairs04, geometryD7Chunk049_pairs05, geometryD7Chunk049_pairs06, geometryD7Chunk049_pairs07, geometryD7Chunk049_pairs08, geometryD7Chunk049_pairs09, geometryD7Chunk049_pairs10, geometryD7Chunk049_pairs11, geometryD7Chunk049_pairs12, geometryD7Chunk049_pairs13, geometryD7Chunk049_pairs14, geometryD7Chunk049_pairs15, geometryD7Chunk049_pairs16, geometryD7Chunk049_pairs17, geometryD7Chunk049_pairs18, geometryD7Chunk049_pairs19] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows01 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows02 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows03 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows04 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows05 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows06 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows07 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows08 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows09 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows10 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows11 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows12 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows13 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows14 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows15 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows16 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows17 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 64 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows18 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 68 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows19 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 72 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows20 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 76 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows21 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 80 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows22 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 84 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows23 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 88 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows24 : sliceAll (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 92 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk049_rows_all : sliceLedger (List.finRange geometryD7Chunk049Packet.masses.length) (geometryD7Chunk049Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk049_rows01, geometryD7Chunk049_rows02, geometryD7Chunk049_rows03, geometryD7Chunk049_rows04, geometryD7Chunk049_rows05, geometryD7Chunk049_rows06, geometryD7Chunk049_rows07, geometryD7Chunk049_rows08, geometryD7Chunk049_rows09, geometryD7Chunk049_rows10, geometryD7Chunk049_rows11, geometryD7Chunk049_rows12, geometryD7Chunk049_rows13, geometryD7Chunk049_rows14, geometryD7Chunk049_rows15, geometryD7Chunk049_rows16, geometryD7Chunk049_rows17, geometryD7Chunk049_rows18, geometryD7Chunk049_rows19, geometryD7Chunk049_rows20, geometryD7Chunk049_rows21, geometryD7Chunk049_rows22, geometryD7Chunk049_rows23, geometryD7Chunk049_rows24] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_misc : geometryD7Chunk050Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_vertices01 : sliceAll geometryD7Chunk050Packet.geometry.vertices (geometryD7Chunk050Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_vertices02 : sliceAll geometryD7Chunk050Packet.geometry.vertices (geometryD7Chunk050Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_vertices03 : sliceAll geometryD7Chunk050Packet.geometry.vertices (geometryD7Chunk050Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_vertices04 : sliceAll geometryD7Chunk050Packet.geometry.vertices (geometryD7Chunk050Packet.vertexTest compactGrid) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_vertices_all : sliceLedger geometryD7Chunk050Packet.geometry.vertices (geometryD7Chunk050Packet.vertexTest compactGrid) 0 [7, 7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk050_vertices01, geometryD7Chunk050_vertices02, geometryD7Chunk050_vertices03, geometryD7Chunk050_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes01 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes02 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes03 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes04 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes05 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes06 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes07 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes08 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes09 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes10 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes11 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes12 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes13 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes14 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes15 : sliceAll geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_planes_all : sliceLedger geometryD7Chunk050Packet.geometry.planes (fun G => G.check geometryD7Chunk050Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk050_planes01, geometryD7Chunk050_planes02, geometryD7Chunk050_planes03, geometryD7Chunk050_planes04, geometryD7Chunk050_planes05, geometryD7Chunk050_planes06, geometryD7Chunk050_planes07, geometryD7Chunk050_planes08, geometryD7Chunk050_planes09, geometryD7Chunk050_planes10, geometryD7Chunk050_planes11, geometryD7Chunk050_planes12, geometryD7Chunk050_planes13, geometryD7Chunk050_planes14, geometryD7Chunk050_planes15] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs01 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs02 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs03 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs04 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs05 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs06 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs07 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs08 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs09 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs10 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs11 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 50 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs12 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 55 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs13 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 60 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs14 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 65 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs15 : sliceAll (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 70 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_pairs_all : sliceLedger (List.range geometryD7Chunk050Packet.geometry.faces.length) geometryD7Chunk050Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk050_pairs01, geometryD7Chunk050_pairs02, geometryD7Chunk050_pairs03, geometryD7Chunk050_pairs04, geometryD7Chunk050_pairs05, geometryD7Chunk050_pairs06, geometryD7Chunk050_pairs07, geometryD7Chunk050_pairs08, geometryD7Chunk050_pairs09, geometryD7Chunk050_pairs10, geometryD7Chunk050_pairs11, geometryD7Chunk050_pairs12, geometryD7Chunk050_pairs13, geometryD7Chunk050_pairs14, geometryD7Chunk050_pairs15] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows01 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows02 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows03 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows04 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows05 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows06 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows07 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows08 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows09 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows10 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows11 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows12 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows13 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows14 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows15 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows16 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows17 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 64 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows18 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 68 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk050_rows_all : sliceLedger (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk050_rows01, geometryD7Chunk050_rows02, geometryD7Chunk050_rows03, geometryD7Chunk050_rows04, geometryD7Chunk050_rows05, geometryD7Chunk050_rows06, geometryD7Chunk050_rows07, geometryD7Chunk050_rows08, geometryD7Chunk050_rows09, geometryD7Chunk050_rows10, geometryD7Chunk050_rows11, geometryD7Chunk050_rows12, geometryD7Chunk050_rows13, geometryD7Chunk050_rows14, geometryD7Chunk050_rows15, geometryD7Chunk050_rows16, geometryD7Chunk050_rows17, geometryD7Chunk050_rows18] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_misc : geometryD7Chunk052Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_vertices01 : sliceAll geometryD7Chunk052Packet.geometry.vertices (geometryD7Chunk052Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_vertices02 : sliceAll geometryD7Chunk052Packet.geometry.vertices (geometryD7Chunk052Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_vertices03 : sliceAll geometryD7Chunk052Packet.geometry.vertices (geometryD7Chunk052Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_vertices04 : sliceAll geometryD7Chunk052Packet.geometry.vertices (geometryD7Chunk052Packet.vertexTest compactGrid) 21 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_vertices_all : sliceLedger geometryD7Chunk052Packet.geometry.vertices (geometryD7Chunk052Packet.vertexTest compactGrid) 0 [7, 7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk052_vertices01, geometryD7Chunk052_vertices02, geometryD7Chunk052_vertices03, geometryD7Chunk052_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes01 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes02 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes03 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes04 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes05 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes06 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes07 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes08 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes09 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes10 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes11 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes12 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes13 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 48 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_planes_all : sliceLedger geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk052_planes01, geometryD7Chunk052_planes02, geometryD7Chunk052_planes03, geometryD7Chunk052_planes04, geometryD7Chunk052_planes05, geometryD7Chunk052_planes06, geometryD7Chunk052_planes07, geometryD7Chunk052_planes08, geometryD7Chunk052_planes09, geometryD7Chunk052_planes10, geometryD7Chunk052_planes11, geometryD7Chunk052_planes12, geometryD7Chunk052_planes13] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_pairs01 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_pairs02 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_pairs03 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_pairs04 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_pairs05 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_pairs06 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_pairs07 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_pairs08 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_pairs09 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_pairs10 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_pairs11 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 50 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_pairs_all : sliceLedger (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk052_pairs01, geometryD7Chunk052_pairs02, geometryD7Chunk052_pairs03, geometryD7Chunk052_pairs04, geometryD7Chunk052_pairs05, geometryD7Chunk052_pairs06, geometryD7Chunk052_pairs07, geometryD7Chunk052_pairs08, geometryD7Chunk052_pairs09, geometryD7Chunk052_pairs10, geometryD7Chunk052_pairs11] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows01 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows02 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows03 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows04 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows05 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows06 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows07 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows08 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows09 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows10 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows11 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows12 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows13 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows14 : sliceAll (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 52 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk052_rows_all : sliceLedger (List.finRange geometryD7Chunk052Packet.masses.length) (geometryD7Chunk052Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk052_rows01, geometryD7Chunk052_rows02, geometryD7Chunk052_rows03, geometryD7Chunk052_rows04, geometryD7Chunk052_rows05, geometryD7Chunk052_rows06, geometryD7Chunk052_rows07, geometryD7Chunk052_rows08, geometryD7Chunk052_rows09, geometryD7Chunk052_rows10, geometryD7Chunk052_rows11, geometryD7Chunk052_rows12, geometryD7Chunk052_rows13, geometryD7Chunk052_rows14] <;> decide

end Goldbach.DS6.Finite

import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6Data225SampleSplit

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD7DataBlock16 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk001 : List (CompactSampleData 7) := [
  ⟨⟨![13540, 13716, 13804, 13980, 14024, 14046, 14090], 27⟩, ⟨⟨34040000000, 34440000000⟩, ⟨35346666648, 36057777658⟩, ⟨34720000000, 34720000000⟩, ⟨34720000000, 33724444642⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_component0_pos : compactSamplesD7Chunk001.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_component0_neg : compactSamplesD7Chunk001.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_component0 : compactSamplesD7Chunk001.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk001_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk001_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_component1_pos : compactSamplesD7Chunk001.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_component1_neg : compactSamplesD7Chunk001.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_component1 : compactSamplesD7Chunk001.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk001_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk001_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_component2_pos : compactSamplesD7Chunk001.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_component2_neg : compactSamplesD7Chunk001.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_component2 : compactSamplesD7Chunk001.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk001_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk001_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_component3_pos : compactSamplesD7Chunk001.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_component3_neg : compactSamplesD7Chunk001.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_component3 : compactSamplesD7Chunk001.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk001_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk001_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk001_checked : compactSamplesD7Chunk001.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk001_component0 compactSamplesD7Chunk001_component1 compactSamplesD7Chunk001_component2 compactSamplesD7Chunk001_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk002 : List (CompactSampleData 7) := [
  ⟨⟨![12436, 12612, 12700, 12876, 13096, 13118, 13162], 25⟩, ⟨⟨34080000000, 34440000000⟩, ⟨35386666648, 36057777658⟩, ⟨34720000000, 34690000000⟩, ⟨34720000000, 33720000198⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_component0_pos : compactSamplesD7Chunk002.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_component0_neg : compactSamplesD7Chunk002.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_component0 : compactSamplesD7Chunk002.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk002_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk002_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_component1_pos : compactSamplesD7Chunk002.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_component1_neg : compactSamplesD7Chunk002.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_component1 : compactSamplesD7Chunk002.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk002_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk002_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_component2_pos : compactSamplesD7Chunk002.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_component2_neg : compactSamplesD7Chunk002.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_component2 : compactSamplesD7Chunk002.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk002_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk002_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_component3_pos : compactSamplesD7Chunk002.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_component3_neg : compactSamplesD7Chunk002.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_component3 : compactSamplesD7Chunk002.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk002_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk002_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk002_checked : compactSamplesD7Chunk002.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk002_component0 compactSamplesD7Chunk002_component1 compactSamplesD7Chunk002_component2 compactSamplesD7Chunk002_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk003 : List (CompactSampleData 7) := [
  ⟨⟨![13408, 13584, 13672, 13936, 14112, 14222, 14266], 27⟩, ⟨⟨34120000000, 34440000000⟩, ⟨35426666648, 36057777658⟩, ⟨34720000000, 34660000000⟩, ⟨34720000000, 33715555754⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_component0_pos : compactSamplesD7Chunk003.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_component0_neg : compactSamplesD7Chunk003.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_component0 : compactSamplesD7Chunk003.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk003_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk003_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_component1_pos : compactSamplesD7Chunk003.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_component1_neg : compactSamplesD7Chunk003.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_component1 : compactSamplesD7Chunk003.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk003_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk003_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_component2_pos : compactSamplesD7Chunk003.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_component2_neg : compactSamplesD7Chunk003.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_component2 : compactSamplesD7Chunk003.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk003_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk003_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_component3_pos : compactSamplesD7Chunk003.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_component3_neg : compactSamplesD7Chunk003.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_component3 : compactSamplesD7Chunk003.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk003_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk003_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk003_checked : compactSamplesD7Chunk003.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk003_component0 compactSamplesD7Chunk003_component1 compactSamplesD7Chunk003_component2 compactSamplesD7Chunk003_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk004 : List (CompactSampleData 7) := [
  ⟨⟨![14380, 14556, 14644, 14996, 15172, 15260, 15392], 29⟩, ⟨⟨34160000000, 34440000000⟩, ⟨35466666648, 36057777658⟩, ⟨34720000000, 34630000000⟩, ⟨34720000000, 33711111310⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_component0_pos : compactSamplesD7Chunk004.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_component0_neg : compactSamplesD7Chunk004.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_component0 : compactSamplesD7Chunk004.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk004_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk004_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_component1_pos : compactSamplesD7Chunk004.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_component1_neg : compactSamplesD7Chunk004.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_component1 : compactSamplesD7Chunk004.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk004_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk004_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_component2_pos : compactSamplesD7Chunk004.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_component2_neg : compactSamplesD7Chunk004.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_component2 : compactSamplesD7Chunk004.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk004_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk004_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_component3_pos : compactSamplesD7Chunk004.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_component3_neg : compactSamplesD7Chunk004.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_component3 : compactSamplesD7Chunk004.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk004_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk004_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk004_checked : compactSamplesD7Chunk004.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk004_component0 compactSamplesD7Chunk004_component1 compactSamplesD7Chunk004_component2 compactSamplesD7Chunk004_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk005 : List (CompactSampleData 7) := [
  ⟨⟨![14336, 14512, 14600, 15040, 15216, 15304, 15392], 29⟩, ⟨⟨34200000000, 34440000000⟩, ⟨35506666648, 36057777658⟩, ⟨34720000000, 34600000000⟩, ⟨34720000000, 33706666866⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_component0_pos : compactSamplesD7Chunk005.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_component0_neg : compactSamplesD7Chunk005.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_component0 : compactSamplesD7Chunk005.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk005_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk005_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_component1_pos : compactSamplesD7Chunk005.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_component1_neg : compactSamplesD7Chunk005.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_component1 : compactSamplesD7Chunk005.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk005_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk005_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_component2_pos : compactSamplesD7Chunk005.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_component2_neg : compactSamplesD7Chunk005.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_component2 : compactSamplesD7Chunk005.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk005_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk005_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_component3_pos : compactSamplesD7Chunk005.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_component3_neg : compactSamplesD7Chunk005.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_component3 : compactSamplesD7Chunk005.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk005_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk005_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk005_checked : compactSamplesD7Chunk005.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk005_component0 compactSamplesD7Chunk005_component1 compactSamplesD7Chunk005_component2 compactSamplesD7Chunk005_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk006 : List (CompactSampleData 7) := [
  ⟨⟨![12304, 12480, 12744, 12832, 13008, 13294, 13338], 25⟩, ⟨⟨34160000000, 34440000000⟩, ⟨35466666648, 36057777658⟩, ⟨34720000000, 34630000000⟩, ⟨34720000000, 33711111310⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_component0_pos : compactSamplesD7Chunk006.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_component0_neg : compactSamplesD7Chunk006.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_component0 : compactSamplesD7Chunk006.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk006_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk006_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_component1_pos : compactSamplesD7Chunk006.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_component1_neg : compactSamplesD7Chunk006.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_component1 : compactSamplesD7Chunk006.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk006_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk006_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_component2_pos : compactSamplesD7Chunk006.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_component2_neg : compactSamplesD7Chunk006.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_component2 : compactSamplesD7Chunk006.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk006_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk006_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_component3_pos : compactSamplesD7Chunk006.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_component3_neg : compactSamplesD7Chunk006.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_component3 : compactSamplesD7Chunk006.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk006_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk006_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk006_checked : compactSamplesD7Chunk006.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk006_component0 compactSamplesD7Chunk006_component1 compactSamplesD7Chunk006_component2 compactSamplesD7Chunk006_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk007 : List (CompactSampleData 7) := [
  ⟨⟨![13276, 13452, 13716, 13892, 14068, 14332, 14464], 27⟩, ⟨⟨34200000000, 34440000000⟩, ⟨35506666648, 36057777658⟩, ⟨34720000000, 34600000000⟩, ⟨34720000000, 33706666866⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_component0_pos : compactSamplesD7Chunk007.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_component0_neg : compactSamplesD7Chunk007.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_component0 : compactSamplesD7Chunk007.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk007_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk007_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_component1_pos : compactSamplesD7Chunk007.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_component1_neg : compactSamplesD7Chunk007.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_component1 : compactSamplesD7Chunk007.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk007_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk007_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_component2_pos : compactSamplesD7Chunk007.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_component2_neg : compactSamplesD7Chunk007.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_component2 : compactSamplesD7Chunk007.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk007_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk007_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_component3_pos : compactSamplesD7Chunk007.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_component3_neg : compactSamplesD7Chunk007.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_component3 : compactSamplesD7Chunk007.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk007_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk007_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk007_checked : compactSamplesD7Chunk007.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk007_component0 compactSamplesD7Chunk007_component1 compactSamplesD7Chunk007_component2 compactSamplesD7Chunk007_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk008 : List (CompactSampleData 7) := [
  ⟨⟨![13232, 13408, 13672, 13936, 14112, 14376, 14464], 27⟩, ⟨⟨34240000000, 34440000000⟩, ⟨35546666648, 36057777658⟩, ⟨34720000000, 34570000000⟩, ⟨34720000000, 33702222422⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_component0_pos : compactSamplesD7Chunk008.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_component0_neg : compactSamplesD7Chunk008.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_component0 : compactSamplesD7Chunk008.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk008_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk008_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_component1_pos : compactSamplesD7Chunk008.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_component1_neg : compactSamplesD7Chunk008.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_component1 : compactSamplesD7Chunk008.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk008_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk008_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_component2_pos : compactSamplesD7Chunk008.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_component2_neg : compactSamplesD7Chunk008.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_component2 : compactSamplesD7Chunk008.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk008_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk008_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_component3_pos : compactSamplesD7Chunk008.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_component3_neg : compactSamplesD7Chunk008.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_component3 : compactSamplesD7Chunk008.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk008_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk008_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk008_checked : compactSamplesD7Chunk008.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk008_component0 compactSamplesD7Chunk008_component1 compactSamplesD7Chunk008_component2 compactSamplesD7Chunk008_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk009 : List (CompactSampleData 7) := [
  ⟨⟨![11266, 11442, 11728, 11816, 12014, 12190, 12344], 23⟩, ⟨⟨34240000000, 34440000000⟩, ⟨35546666648, 36057777658⟩, ⟨34720000000, 34570000000⟩, ⟨34720000000, 33702222422⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_component0_pos : compactSamplesD7Chunk009.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_component0_neg : compactSamplesD7Chunk009.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_component0 : compactSamplesD7Chunk009.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk009_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk009_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_component1_pos : compactSamplesD7Chunk009.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_component1_neg : compactSamplesD7Chunk009.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_component1 : compactSamplesD7Chunk009.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk009_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk009_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_component2_pos : compactSamplesD7Chunk009.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_component2_neg : compactSamplesD7Chunk009.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_component2 : compactSamplesD7Chunk009.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk009_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk009_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_component3_pos : compactSamplesD7Chunk009.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_component3_neg : compactSamplesD7Chunk009.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_component3 : compactSamplesD7Chunk009.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk009_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk009_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk009_checked : compactSamplesD7Chunk009.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk009_component0 compactSamplesD7Chunk009_component1 compactSamplesD7Chunk009_component2 compactSamplesD7Chunk009_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk010 : List (CompactSampleData 7) := [
  ⟨⟨![11222, 11398, 11684, 11860, 12058, 12234, 12344], 23⟩, ⟨⟨34280000000, 34440000000⟩, ⟨35586666648, 36057777658⟩, ⟨34720000000, 34540000000⟩, ⟨34720000000, 33697777978⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_component0_pos : compactSamplesD7Chunk010.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_component0_neg : compactSamplesD7Chunk010.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_component0 : compactSamplesD7Chunk010.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk010_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk010_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_component1_pos : compactSamplesD7Chunk010.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_component1_neg : compactSamplesD7Chunk010.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_component1 : compactSamplesD7Chunk010.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk010_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk010_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_component2_pos : compactSamplesD7Chunk010.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_component2_neg : compactSamplesD7Chunk010.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_component2 : compactSamplesD7Chunk010.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk010_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk010_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_component3_pos : compactSamplesD7Chunk010.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_component3_neg : compactSamplesD7Chunk010.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_component3 : compactSamplesD7Chunk010.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk010_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk010_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk010_checked : compactSamplesD7Chunk010.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk010_component0 compactSamplesD7Chunk010_component1 compactSamplesD7Chunk010_component2 compactSamplesD7Chunk010_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk011 : List (CompactSampleData 7) := [
  ⟨⟨![10206, 10382, 10712, 10800, 11042, 11218, 11240], 21⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_component0_pos : compactSamplesD7Chunk011.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_component0_neg : compactSamplesD7Chunk011.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_component0 : compactSamplesD7Chunk011.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk011_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk011_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_component1_pos : compactSamplesD7Chunk011.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_component1_neg : compactSamplesD7Chunk011.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_component1 : compactSamplesD7Chunk011.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk011_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk011_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_component2_pos : compactSamplesD7Chunk011.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_component2_neg : compactSamplesD7Chunk011.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_component2 : compactSamplesD7Chunk011.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk011_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk011_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_component3_pos : compactSamplesD7Chunk011.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_component3_neg : compactSamplesD7Chunk011.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_component3 : compactSamplesD7Chunk011.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk011_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk011_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk011_checked : compactSamplesD7Chunk011.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk011_component0 compactSamplesD7Chunk011_component1 compactSamplesD7Chunk011_component2 compactSamplesD7Chunk011_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk012 : List (CompactSampleData 7) := [
  ⟨⟨![16819, 17041, 18033, 18167, 18212, 18434, 19294], 35⟩, ⟨⟨34280000000, 34440000000⟩, ⟨35586666648, 36057777658⟩, ⟨34720000000, 34540000000⟩, ⟨34720000000, 33697777978⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_component0_pos : compactSamplesD7Chunk012.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_component0_neg : compactSamplesD7Chunk012.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_component0 : compactSamplesD7Chunk012.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk012_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk012_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_component1_pos : compactSamplesD7Chunk012.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_component1_neg : compactSamplesD7Chunk012.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_component1 : compactSamplesD7Chunk012.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk012_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk012_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_component2_pos : compactSamplesD7Chunk012.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_component2_neg : compactSamplesD7Chunk012.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_component2 : compactSamplesD7Chunk012.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk012_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk012_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_component3_pos : compactSamplesD7Chunk012.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_component3_neg : compactSamplesD7Chunk012.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_component3 : compactSamplesD7Chunk012.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk012_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk012_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk012_checked : compactSamplesD7Chunk012.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk012_component0 compactSamplesD7Chunk012_component1 compactSamplesD7Chunk012_component2 compactSamplesD7Chunk012_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk013 : List (CompactSampleData 7) := [
  ⟨⟨![16752, 16974, 17966, 18234, 18279, 18501, 19294], 35⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_component0_pos : compactSamplesD7Chunk013.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_component0_neg : compactSamplesD7Chunk013.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_component0 : compactSamplesD7Chunk013.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk013_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk013_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_component1_pos : compactSamplesD7Chunk013.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_component1_neg : compactSamplesD7Chunk013.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_component1 : compactSamplesD7Chunk013.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk013_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk013_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_component2_pos : compactSamplesD7Chunk013.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_component2_neg : compactSamplesD7Chunk013.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_component2 : compactSamplesD7Chunk013.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk013_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk013_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_component3_pos : compactSamplesD7Chunk013.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_component3_neg : compactSamplesD7Chunk013.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_component3 : compactSamplesD7Chunk013.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk013_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk013_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk013_checked : compactSamplesD7Chunk013.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk013_component0 compactSamplesD7Chunk013_component1 compactSamplesD7Chunk013_component2 compactSamplesD7Chunk013_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk014 : List (CompactSampleData 7) := [
  ⟨⟨![14762, 14984, 15987, 16121, 16233, 16455, 17058], 31⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_component0_pos : compactSamplesD7Chunk014.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_component0_neg : compactSamplesD7Chunk014.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_component0 : compactSamplesD7Chunk014.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk014_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk014_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_component1_pos : compactSamplesD7Chunk014.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_component1_neg : compactSamplesD7Chunk014.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_component1 : compactSamplesD7Chunk014.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk014_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk014_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_component2_pos : compactSamplesD7Chunk014.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_component2_neg : compactSamplesD7Chunk014.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_component2 : compactSamplesD7Chunk014.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk014_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk014_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_component3_pos : compactSamplesD7Chunk014.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_component3_neg : compactSamplesD7Chunk014.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_component3 : compactSamplesD7Chunk014.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk014_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk014_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk014_checked : compactSamplesD7Chunk014.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk014_component0 compactSamplesD7Chunk014_component1 compactSamplesD7Chunk014_component2 compactSamplesD7Chunk014_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk015 : List (CompactSampleData 7) := [
  ⟨⟨![16109, 16331, 17585, 17719, 17786, 18142, 18728], 34⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_component0_pos : compactSamplesD7Chunk015.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_component0_neg : compactSamplesD7Chunk015.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_component0 : compactSamplesD7Chunk015.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk015_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk015_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_component1_pos : compactSamplesD7Chunk015.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_component1_neg : compactSamplesD7Chunk015.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_component1 : compactSamplesD7Chunk015.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk015_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk015_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_component2_pos : compactSamplesD7Chunk015.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_component2_neg : compactSamplesD7Chunk015.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_component2 : compactSamplesD7Chunk015.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk015_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk015_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_component3_pos : compactSamplesD7Chunk015.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_component3_neg : compactSamplesD7Chunk015.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_component3 : compactSamplesD7Chunk015.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk015_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk015_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk015_checked : compactSamplesD7Chunk015.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk015_component0 compactSamplesD7Chunk015_component1 compactSamplesD7Chunk015_component2 compactSamplesD7Chunk015_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk016 : List (CompactSampleData 7) := [
  ⟨⟨![13567, 13789, 15112, 15246, 15313, 15447, 15926], 29⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_component0_pos : compactSamplesD7Chunk016.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_component0_neg : compactSamplesD7Chunk016.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_component0 : compactSamplesD7Chunk016.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk016_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk016_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_component1_pos : compactSamplesD7Chunk016.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_component1_neg : compactSamplesD7Chunk016.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_component1 : compactSamplesD7Chunk016.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk016_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk016_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_component2_pos : compactSamplesD7Chunk016.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_component2_neg : compactSamplesD7Chunk016.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_component2 : compactSamplesD7Chunk016.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk016_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk016_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_component3_pos : compactSamplesD7Chunk016.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_component3_neg : compactSamplesD7Chunk016.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_component3 : compactSamplesD7Chunk016.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk016_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk016_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk016_checked : compactSamplesD7Chunk016.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk016_component0 compactSamplesD7Chunk016_component1 compactSamplesD7Chunk016_component2 compactSamplesD7Chunk016_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk017 : List (CompactSampleData 7) := [
  ⟨⟨![11288, 11508, 11684, 11772, 11948, 12278, 12322], 23⟩, ⟨⟨34200000000, 34440000000⟩, ⟨35506666648, 36057777658⟩, ⟨34720000000, 34600000000⟩, ⟨34720000000, 33706666866⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_component0_pos : compactSamplesD7Chunk017.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_component0_neg : compactSamplesD7Chunk017.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_component0 : compactSamplesD7Chunk017.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk017_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk017_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_component1_pos : compactSamplesD7Chunk017.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_component1_neg : compactSamplesD7Chunk017.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_component1 : compactSamplesD7Chunk017.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk017_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk017_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_component2_pos : compactSamplesD7Chunk017.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_component2_neg : compactSamplesD7Chunk017.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_component2 : compactSamplesD7Chunk017.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk017_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk017_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_component3_pos : compactSamplesD7Chunk017.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_component3_neg : compactSamplesD7Chunk017.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_component3 : compactSamplesD7Chunk017.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk017_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk017_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk017_checked : compactSamplesD7Chunk017.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk017_component0 compactSamplesD7Chunk017_component1 compactSamplesD7Chunk017_component2 compactSamplesD7Chunk017_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk018 : List (CompactSampleData 7) := [
  ⟨⟨![12260, 12480, 12656, 12832, 13008, 13316, 13448], 25⟩, ⟨⟨34240000000, 34440000000⟩, ⟨35546666648, 36057777658⟩, ⟨34720000000, 34570000000⟩, ⟨34720000000, 33702222422⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_component0_pos : compactSamplesD7Chunk018.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_component0_neg : compactSamplesD7Chunk018.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_component0 : compactSamplesD7Chunk018.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk018_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk018_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_component1_pos : compactSamplesD7Chunk018.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_component1_neg : compactSamplesD7Chunk018.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_component1 : compactSamplesD7Chunk018.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk018_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk018_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_component2_pos : compactSamplesD7Chunk018.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_component2_neg : compactSamplesD7Chunk018.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_component2 : compactSamplesD7Chunk018.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk018_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk018_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_component3_pos : compactSamplesD7Chunk018.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_component3_neg : compactSamplesD7Chunk018.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_component3 : compactSamplesD7Chunk018.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk018_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk018_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk018_checked : compactSamplesD7Chunk018.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk018_component0 compactSamplesD7Chunk018_component1 compactSamplesD7Chunk018_component2 compactSamplesD7Chunk018_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk019 : List (CompactSampleData 7) := [
  ⟨⟨![12216, 12436, 12612, 12876, 13052, 13360, 13448], 25⟩, ⟨⟨34280000000, 34440000000⟩, ⟨35586666648, 36057777658⟩, ⟨34720000000, 34540000000⟩, ⟨34720000000, 33697777978⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_component0_pos : compactSamplesD7Chunk019.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_component0_neg : compactSamplesD7Chunk019.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_component0 : compactSamplesD7Chunk019.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk019_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk019_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_component1_pos : compactSamplesD7Chunk019.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_component1_neg : compactSamplesD7Chunk019.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_component1 : compactSamplesD7Chunk019.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk019_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk019_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_component2_pos : compactSamplesD7Chunk019.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_component2_neg : compactSamplesD7Chunk019.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_component2 : compactSamplesD7Chunk019.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk019_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk019_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_component3_pos : compactSamplesD7Chunk019.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_component3_neg : compactSamplesD7Chunk019.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_component3 : compactSamplesD7Chunk019.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk019_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk019_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk019_checked : compactSamplesD7Chunk019.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk019_component0 compactSamplesD7Chunk019_component1 compactSamplesD7Chunk019_component2 compactSamplesD7Chunk019_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk020 : List (CompactSampleData 7) := [
  ⟨⟨![10250, 10470, 10668, 10756, 10954, 11174, 11328], 21⟩, ⟨⟨34280000000, 34440000000⟩, ⟨35586666648, 36057777658⟩, ⟨34720000000, 34540000000⟩, ⟨34720000000, 33697777978⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_component0_pos : compactSamplesD7Chunk020.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_component0_neg : compactSamplesD7Chunk020.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_component0 : compactSamplesD7Chunk020.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk020_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk020_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_component1_pos : compactSamplesD7Chunk020.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_component1_neg : compactSamplesD7Chunk020.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_component1 : compactSamplesD7Chunk020.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk020_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk020_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_component2_pos : compactSamplesD7Chunk020.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_component2_neg : compactSamplesD7Chunk020.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_component2 : compactSamplesD7Chunk020.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk020_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk020_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_component3_pos : compactSamplesD7Chunk020.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_component3_neg : compactSamplesD7Chunk020.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_component3 : compactSamplesD7Chunk020.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk020_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk020_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk020_checked : compactSamplesD7Chunk020.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk020_component0 compactSamplesD7Chunk020_component1 compactSamplesD7Chunk020_component2 compactSamplesD7Chunk020_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk199 : List (CompactSampleData 7) := [
  ⟨⟨![22951, 23095, 23341, 24746, 24866, 25988, 27813], 48⟩, ⟨⟨29710000000, 29640000000⟩, ⟨30844444432, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28863770014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_component0_pos : compactSamplesD7Chunk199.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_component0_neg : compactSamplesD7Chunk199.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_component0 : compactSamplesD7Chunk199.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk199_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk199_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_component1_pos : compactSamplesD7Chunk199.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_component1_neg : compactSamplesD7Chunk199.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_component1 : compactSamplesD7Chunk199.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk199_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk199_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_component2_pos : compactSamplesD7Chunk199.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_component2_neg : compactSamplesD7Chunk199.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_component2 : compactSamplesD7Chunk199.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk199_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk199_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_component3_pos : compactSamplesD7Chunk199.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_component3_neg : compactSamplesD7Chunk199.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_component3 : compactSamplesD7Chunk199.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk199_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk199_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk199_checked : compactSamplesD7Chunk199.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk199_component0 compactSamplesD7Chunk199_component1 compactSamplesD7Chunk199_component2 compactSamplesD7Chunk199_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk200 : List (CompactSampleData 7) := [
  ⟨⟨![18257, 18500, 18713, 19088, 19213, 20540, 22489], 38⟩, ⟨⟨29710000000, 29640000000⟩, ⟨30853333320, 30955555450⟩, ⟨29760000000, 29550000000⟩, ⟨29760000000, 28863254142⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_component0_pos : compactSamplesD7Chunk200.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_component0_neg : compactSamplesD7Chunk200.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_component0 : compactSamplesD7Chunk200.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk200_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk200_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_component1_pos : compactSamplesD7Chunk200.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_component1_neg : compactSamplesD7Chunk200.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_component1 : compactSamplesD7Chunk200.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk200_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk200_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_component2_pos : compactSamplesD7Chunk200.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_component2_neg : compactSamplesD7Chunk200.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_component2 : compactSamplesD7Chunk200.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk200_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk200_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_component3_pos : compactSamplesD7Chunk200.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_component3_neg : compactSamplesD7Chunk200.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_component3 : compactSamplesD7Chunk200.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk200_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk200_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk200_checked : compactSamplesD7Chunk200.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk200_component0 compactSamplesD7Chunk200_component1 compactSamplesD7Chunk200_component2 compactSamplesD7Chunk200_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk201 : List (CompactSampleData 7) := [
  ⟨⟨![17852, 17970, 18242, 18492, 18617, 20046, 21981], 37⟩, ⟨⟨29750000000, 29640000000⟩, ⟨30893333320, 30955555450⟩, ⟨29760000000, 29530000000⟩, ⟨29760000000, 28858293826⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_component0_pos : compactSamplesD7Chunk201.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_component0_neg : compactSamplesD7Chunk201.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_component0 : compactSamplesD7Chunk201.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk201_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk201_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_component1_pos : compactSamplesD7Chunk201.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_component1_neg : compactSamplesD7Chunk201.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_component1 : compactSamplesD7Chunk201.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk201_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk201_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_component2_pos : compactSamplesD7Chunk201.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_component2_neg : compactSamplesD7Chunk201.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_component2 : compactSamplesD7Chunk201.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk201_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk201_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_component3_pos : compactSamplesD7Chunk201.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_component3_neg : compactSamplesD7Chunk201.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_component3 : compactSamplesD7Chunk201.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk201_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk201_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk201_checked : compactSamplesD7Chunk201.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk201_component0 compactSamplesD7Chunk201_component1 compactSamplesD7Chunk201_component2 compactSamplesD7Chunk201_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk202 : List (CompactSampleData 7) := [
  ⟨⟨![19457, 19575, 19634, 19884, 20009, 21540, 23901], 40⟩, ⟨⟨29790000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29510000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_component0_pos : compactSamplesD7Chunk202.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_component0_neg : compactSamplesD7Chunk202.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_component0 : compactSamplesD7Chunk202.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk202_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk202_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_component1_pos : compactSamplesD7Chunk202.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_component1_neg : compactSamplesD7Chunk202.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_component1 : compactSamplesD7Chunk202.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk202_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk202_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_component2_pos : compactSamplesD7Chunk202.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_component2_neg : compactSamplesD7Chunk202.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_component2 : compactSamplesD7Chunk202.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk202_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk202_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_component3_pos : compactSamplesD7Chunk202.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_component3_neg : compactSamplesD7Chunk202.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_component3 : compactSamplesD7Chunk202.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk202_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk202_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk202_checked : compactSamplesD7Chunk202.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk202_component0 compactSamplesD7Chunk202_component1 compactSamplesD7Chunk202_component2 compactSamplesD7Chunk202_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk203 : List (CompactSampleData 7) := [
  ⟨⟨![21113, 21373, 21503, 21609, 23194, 24059, 25549], 44⟩, ⟨⟨29500000000, 29640000000⟩, ⟨30693333320, 30955555450⟩, ⟨29760000000, 29680000000⟩, ⟨29760000000, 28883095406⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_component0_pos : compactSamplesD7Chunk203.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_component0_neg : compactSamplesD7Chunk203.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_component0 : compactSamplesD7Chunk203.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk203_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk203_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_component1_pos : compactSamplesD7Chunk203.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_component1_neg : compactSamplesD7Chunk203.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_component1 : compactSamplesD7Chunk203.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk203_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk203_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_component2_pos : compactSamplesD7Chunk203.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_component2_neg : compactSamplesD7Chunk203.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_component2 : compactSamplesD7Chunk203.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk203_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk203_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_component3_pos : compactSamplesD7Chunk203.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_component3_neg : compactSamplesD7Chunk203.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_component3 : compactSamplesD7Chunk203.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk203_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk203_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk203_checked : compactSamplesD7Chunk203.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk203_component0 compactSamplesD7Chunk203_component1 compactSamplesD7Chunk203_component2 compactSamplesD7Chunk203_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk204 : List (CompactSampleData 7) := [
  ⟨⟨![20037, 20325, 20469, 20805, 22252, 23015, 24297], 42⟩, ⟨⟨29540000000, 29640000000⟩, ⟨30724444432, 30955555450⟩, ⟨29760000000, 29650000000⟩, ⟨29760000000, 28878650962⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_component0_pos : compactSamplesD7Chunk204.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_component0_neg : compactSamplesD7Chunk204.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_component0 : compactSamplesD7Chunk204.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk204_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk204_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_component1_pos : compactSamplesD7Chunk204.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_component1_neg : compactSamplesD7Chunk204.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_component1 : compactSamplesD7Chunk204.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk204_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk204_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_component2_pos : compactSamplesD7Chunk204.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_component2_neg : compactSamplesD7Chunk204.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_component2 : compactSamplesD7Chunk204.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk204_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk204_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_component3_pos : compactSamplesD7Chunk204.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_component3_neg : compactSamplesD7Chunk204.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_component3 : compactSamplesD7Chunk204.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk204_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk204_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk204_checked : compactSamplesD7Chunk204.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk204_component0 compactSamplesD7Chunk204_component1 compactSamplesD7Chunk204_component2 compactSamplesD7Chunk204_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk205 : List (CompactSampleData 7) := [
  ⟨⟨![17083, 17399, 17649, 17833, 19194, 19697, 20745], 36⟩, ⟨⟨29580000000, 29640000000⟩, ⟨30755555544, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28874206518⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_component0_pos : compactSamplesD7Chunk205.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_component0_neg : compactSamplesD7Chunk205.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_component0 : compactSamplesD7Chunk205.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk205_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk205_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_component1_pos : compactSamplesD7Chunk205.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_component1_neg : compactSamplesD7Chunk205.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_component1 : compactSamplesD7Chunk205.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk205_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk205_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_component2_pos : compactSamplesD7Chunk205.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_component2_neg : compactSamplesD7Chunk205.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_component2 : compactSamplesD7Chunk205.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk205_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk205_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_component3_pos : compactSamplesD7Chunk205.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_component3_neg : compactSamplesD7Chunk205.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_component3 : compactSamplesD7Chunk205.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk205_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk205_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk205_checked : compactSamplesD7Chunk205.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk205_component0 compactSamplesD7Chunk205_component1 compactSamplesD7Chunk205_component2 compactSamplesD7Chunk205_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk206 : List (CompactSampleData 7) := [
  ⟨⟨![15658, 15908, 16246, 16342, 17225, 18052, 19369], 33⟩, ⟨⟨29540000000, 29640000000⟩, ⟨30733333320, 30955555450⟩, ⟨29760000000, 29660000000⟩, ⟨29760000000, 28878135090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_component0_pos : compactSamplesD7Chunk206.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_component0_neg : compactSamplesD7Chunk206.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_component0 : compactSamplesD7Chunk206.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk206_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk206_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_component1_pos : compactSamplesD7Chunk206.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_component1_neg : compactSamplesD7Chunk206.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_component1 : compactSamplesD7Chunk206.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk206_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk206_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_component2_pos : compactSamplesD7Chunk206.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_component2_neg : compactSamplesD7Chunk206.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_component2 : compactSamplesD7Chunk206.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk206_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk206_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_component3_pos : compactSamplesD7Chunk206.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_component3_neg : compactSamplesD7Chunk206.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_component3 : compactSamplesD7Chunk206.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk206_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk206_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk206_checked : compactSamplesD7Chunk206.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk206_component0 compactSamplesD7Chunk206_component1 compactSamplesD7Chunk206_component2 compactSamplesD7Chunk206_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk207 : List (CompactSampleData 7) := [
  ⟨⟨![16025, 16303, 16683, 17055, 17897, 18622, 19815], 34⟩, ⟨⟨29580000000, 29640000000⟩, ⟨30764444432, 30955555450⟩, ⟨29760000000, 29630000000⟩, ⟨29760000000, 28873690646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_component0_pos : compactSamplesD7Chunk207.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_component0_neg : compactSamplesD7Chunk207.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_component0 : compactSamplesD7Chunk207.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk207_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk207_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_component1_pos : compactSamplesD7Chunk207.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_component1_neg : compactSamplesD7Chunk207.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_component1 : compactSamplesD7Chunk207.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk207_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk207_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_component2_pos : compactSamplesD7Chunk207.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_component2_neg : compactSamplesD7Chunk207.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_component2 : compactSamplesD7Chunk207.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk207_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk207_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_component3_pos : compactSamplesD7Chunk207.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_component3_neg : compactSamplesD7Chunk207.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_component3 : compactSamplesD7Chunk207.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk207_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk207_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk207_checked : compactSamplesD7Chunk207.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk207_component0 compactSamplesD7Chunk207_component1 compactSamplesD7Chunk207_component2 compactSamplesD7Chunk207_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk208 : List (CompactSampleData 7) := [
  ⟨⟨![15001, 15307, 15844, 16074, 16991, 17456, 18527], 32⟩, ⟨⟨29620000000, 29640000000⟩, ⟨30795555544, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28869246202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_component0_pos : compactSamplesD7Chunk208.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_component0_neg : compactSamplesD7Chunk208.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_component0 : compactSamplesD7Chunk208.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk208_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk208_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_component1_pos : compactSamplesD7Chunk208.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_component1_neg : compactSamplesD7Chunk208.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_component1 : compactSamplesD7Chunk208.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk208_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk208_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_component2_pos : compactSamplesD7Chunk208.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_component2_neg : compactSamplesD7Chunk208.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_component2 : compactSamplesD7Chunk208.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk208_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk208_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_component3_pos : compactSamplesD7Chunk208.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_component3_neg : compactSamplesD7Chunk208.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_component3 : compactSamplesD7Chunk208.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk208_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk208_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk208_checked : compactSamplesD7Chunk208.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk208_component0 compactSamplesD7Chunk208_component1 compactSamplesD7Chunk208_component2 compactSamplesD7Chunk208_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk209 : List (CompactSampleData 7) := [
  ⟨⟨![15051, 15549, 15632, 15798, 17176, 17605, 18389], 32⟩, ⟨⟨29620000000, 29640000000⟩, ⟨30786666656, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28869762074⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_component0_pos : compactSamplesD7Chunk209.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_component0_neg : compactSamplesD7Chunk209.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_component0 : compactSamplesD7Chunk209.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk209_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk209_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_component1_pos : compactSamplesD7Chunk209.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_component1_neg : compactSamplesD7Chunk209.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_component1 : compactSamplesD7Chunk209.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk209_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk209_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_component2_pos : compactSamplesD7Chunk209.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_component2_neg : compactSamplesD7Chunk209.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_component2 : compactSamplesD7Chunk209.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk209_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk209_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_component3_pos : compactSamplesD7Chunk209.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_component3_neg : compactSamplesD7Chunk209.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_component3 : compactSamplesD7Chunk209.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk209_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk209_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk209_checked : compactSamplesD7Chunk209.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk209_component0 compactSamplesD7Chunk209_component1 compactSamplesD7Chunk209_component2 compactSamplesD7Chunk209_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk210 : List (CompactSampleData 7) := [
  ⟨⟨![14141, 14516, 14729, 14950, 15583, 16382, 17699], 30⟩, ⟨⟨29580000000, 29640000000⟩, ⟨30773333320, 30955555450⟩, ⟨29760000000, 29640000000⟩, ⟨29760000000, 28873174774⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_component0_pos : compactSamplesD7Chunk210.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_component0_neg : compactSamplesD7Chunk210.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_component0 : compactSamplesD7Chunk210.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk210_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk210_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_component1_pos : compactSamplesD7Chunk210.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_component1_neg : compactSamplesD7Chunk210.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_component1 : compactSamplesD7Chunk210.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk210_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk210_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_component2_pos : compactSamplesD7Chunk210.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_component2_neg : compactSamplesD7Chunk210.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_component2 : compactSamplesD7Chunk210.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk210_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk210_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_component3_pos : compactSamplesD7Chunk210.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_component3_neg : compactSamplesD7Chunk210.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_component3 : compactSamplesD7Chunk210.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk210_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk210_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk210_checked : compactSamplesD7Chunk210.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk210_component0 compactSamplesD7Chunk210_component1 compactSamplesD7Chunk210_component2 compactSamplesD7Chunk210_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk211 : List (CompactSampleData 7) := [
  ⟨⟨![14494, 14911, 15152, 15691, 16255, 16952, 18145], 31⟩, ⟨⟨29620000000, 29640000000⟩, ⟨30804444432, 30955555450⟩, ⟨29760000000, 29610000000⟩, ⟨29760000000, 28868730330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_component0_pos : compactSamplesD7Chunk211.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_component0_neg : compactSamplesD7Chunk211.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_component0 : compactSamplesD7Chunk211.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk211_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk211_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_component1_pos : compactSamplesD7Chunk211.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_component1_neg : compactSamplesD7Chunk211.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_component1 : compactSamplesD7Chunk211.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk211_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk211_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_component2_pos : compactSamplesD7Chunk211.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_component2_neg : compactSamplesD7Chunk211.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_component2 : compactSamplesD7Chunk211.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk211_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk211_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_component3_pos : compactSamplesD7Chunk211.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_component3_neg : compactSamplesD7Chunk211.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_component3 : compactSamplesD7Chunk211.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk211_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk211_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk211_checked : compactSamplesD7Chunk211.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk211_component0 compactSamplesD7Chunk211_component1 compactSamplesD7Chunk211_component2 compactSamplesD7Chunk211_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk212 : List (CompactSampleData 7) := [
  ⟨⟨![13117, 13610, 13823, 13948, 14485, 15228, 16589], 28⟩, ⟨⟨29620000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_component0_pos : compactSamplesD7Chunk212.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_component0_neg : compactSamplesD7Chunk212.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_component0 : compactSamplesD7Chunk212.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk212_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk212_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_component1_pos : compactSamplesD7Chunk212.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_component1_neg : compactSamplesD7Chunk212.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_component1 : compactSamplesD7Chunk212.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk212_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk212_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_component2_pos : compactSamplesD7Chunk212.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_component2_neg : compactSamplesD7Chunk212.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_component2 : compactSamplesD7Chunk212.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk212_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk212_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_component3_pos : compactSamplesD7Chunk212.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_component3_neg : compactSamplesD7Chunk212.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_component3 : compactSamplesD7Chunk212.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk212_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk212_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk212_checked : compactSamplesD7Chunk212.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk212_component0 compactSamplesD7Chunk212_component1 compactSamplesD7Chunk212_component2 compactSamplesD7Chunk212_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk213 : List (CompactSampleData 7) := [
  ⟨⟨![11395, 11543, 11617, 11765, 12992, 13319, 13769], 24⟩, ⟨⟨29660000000, 29640000000⟩, ⟨30817777768, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28865317630⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_component0_pos : compactSamplesD7Chunk213.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_component0_neg : compactSamplesD7Chunk213.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_component0 : compactSamplesD7Chunk213.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk213_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk213_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_component1_pos : compactSamplesD7Chunk213.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_component1_neg : compactSamplesD7Chunk213.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_component1 : compactSamplesD7Chunk213.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk213_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk213_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_component2_pos : compactSamplesD7Chunk213.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_component2_neg : compactSamplesD7Chunk213.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_component2 : compactSamplesD7Chunk213.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk213_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk213_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_component3_pos : compactSamplesD7Chunk213.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_component3_neg : compactSamplesD7Chunk213.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_component3 : compactSamplesD7Chunk213.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk213_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk213_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk213_checked : compactSamplesD7Chunk213.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk213_component0 compactSamplesD7Chunk213_component1 compactSamplesD7Chunk213_component2 compactSamplesD7Chunk213_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk214 : List (CompactSampleData 7) := [
  ⟨⟨![22028, 22153, 22366, 23263, 23646, 24844, 27300], 46⟩, ⟨⟨29620000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_component0_pos : compactSamplesD7Chunk214.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_component0_neg : compactSamplesD7Chunk214.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_component0 : compactSamplesD7Chunk214.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk214_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk214_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_component1_pos : compactSamplesD7Chunk214.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_component1_neg : compactSamplesD7Chunk214.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_component1 : compactSamplesD7Chunk214.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk214_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk214_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_component2_pos : compactSamplesD7Chunk214.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_component2_neg : compactSamplesD7Chunk214.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_component2 : compactSamplesD7Chunk214.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk214_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk214_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_component3_pos : compactSamplesD7Chunk214.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_component3_neg : compactSamplesD7Chunk214.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_component3 : compactSamplesD7Chunk214.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk214_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk214_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk214_checked : compactSamplesD7Chunk214.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk214_component0 compactSamplesD7Chunk214_component1 compactSamplesD7Chunk214_component2 compactSamplesD7Chunk214_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk215 : List (CompactSampleData 7) := [
  ⟨⟨![17519, 17658, 17899, 19040, 19326, 20060, 21698], 37⟩, ⟨⟨29660000000, 29640000000⟩, ⟨30844444432, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28863770014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_component0_pos : compactSamplesD7Chunk215.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_component0_neg : compactSamplesD7Chunk215.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_component0 : compactSamplesD7Chunk215.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk215_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk215_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_component1_pos : compactSamplesD7Chunk215.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_component1_neg : compactSamplesD7Chunk215.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_component1 : compactSamplesD7Chunk215.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk215_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk215_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_component2_pos : compactSamplesD7Chunk215.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_component2_neg : compactSamplesD7Chunk215.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_component2 : compactSamplesD7Chunk215.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk215_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk215_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_component3_pos : compactSamplesD7Chunk215.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_component3_neg : compactSamplesD7Chunk215.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_component3 : compactSamplesD7Chunk215.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk215_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk215_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk215_checked : compactSamplesD7Chunk215.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk215_component0 compactSamplesD7Chunk215_component1 compactSamplesD7Chunk215_component2 compactSamplesD7Chunk215_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk216 : List (CompactSampleData 7) := [
  ⟨⟨![15223, 15466, 15679, 16054, 16341, 17288, 19149], 32⟩, ⟨⟨29660000000, 29640000000⟩, ⟨30853333320, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28863254142⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_component0_pos : compactSamplesD7Chunk216.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_component0_neg : compactSamplesD7Chunk216.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_component0 : compactSamplesD7Chunk216.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk216_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk216_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_component1_pos : compactSamplesD7Chunk216.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_component1_neg : compactSamplesD7Chunk216.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_component1 : compactSamplesD7Chunk216.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk216_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk216_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_component2_pos : compactSamplesD7Chunk216.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_component2_neg : compactSamplesD7Chunk216.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_component2 : compactSamplesD7Chunk216.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk216_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk216_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_component3_pos : compactSamplesD7Chunk216.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_component3_neg : compactSamplesD7Chunk216.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_component3 : compactSamplesD7Chunk216.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk216_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk216_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk216_checked : compactSamplesD7Chunk216.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk216_component0 compactSamplesD7Chunk216_component1 compactSamplesD7Chunk216_component2 compactSamplesD7Chunk216_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk217 : List (CompactSampleData 7) := [
  ⟨⟨![14818, 14936, 15208, 15458, 15745, 16794, 18641], 31⟩, ⟨⟨29700000000, 29640000000⟩, ⟨30893333320, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28858293826⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_component0_pos : compactSamplesD7Chunk217.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_component0_neg : compactSamplesD7Chunk217.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_component0 : compactSamplesD7Chunk217.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk217_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk217_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_component1_pos : compactSamplesD7Chunk217.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_component1_neg : compactSamplesD7Chunk217.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_component1 : compactSamplesD7Chunk217.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk217_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk217_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_component2_pos : compactSamplesD7Chunk217.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_component2_neg : compactSamplesD7Chunk217.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_component2 : compactSamplesD7Chunk217.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk217_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk217_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_component3_pos : compactSamplesD7Chunk217.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_component3_neg : compactSamplesD7Chunk217.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_component3 : compactSamplesD7Chunk217.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk217_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk217_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk217_checked : compactSamplesD7Chunk217.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk217_component0 compactSamplesD7Chunk217_component1 compactSamplesD7Chunk217_component2 compactSamplesD7Chunk217_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk218 : List (CompactSampleData 7) := [
  ⟨⟨![16423, 16541, 16600, 16850, 17137, 18288, 20561], 34⟩, ⟨⟨29740000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_component0_pos : compactSamplesD7Chunk218.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_component0_neg : compactSamplesD7Chunk218.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_component0 : compactSamplesD7Chunk218.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk218_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk218_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_component1_pos : compactSamplesD7Chunk218.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_component1_neg : compactSamplesD7Chunk218.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_component1 : compactSamplesD7Chunk218.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk218_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk218_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_component2_pos : compactSamplesD7Chunk218.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_component2_neg : compactSamplesD7Chunk218.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_component2 : compactSamplesD7Chunk218.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk218_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk218_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_component3_pos : compactSamplesD7Chunk218.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_component3_neg : compactSamplesD7Chunk218.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_component3 : compactSamplesD7Chunk218.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk218_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk218_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk218_checked : compactSamplesD7Chunk218.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk218_component0 compactSamplesD7Chunk218_component1 compactSamplesD7Chunk218_component2 compactSamplesD7Chunk218_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk021 : List (CompactSampleData 7) := [
  ⟨⟨![10206, 10426, 10624, 10800, 10998, 11218, 11328], 21⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_component0_pos : compactSamplesD7Chunk021.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_component0_neg : compactSamplesD7Chunk021.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_component0 : compactSamplesD7Chunk021.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk021_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk021_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_component1_pos : compactSamplesD7Chunk021.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_component1_neg : compactSamplesD7Chunk021.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_component1 : compactSamplesD7Chunk021.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk021_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk021_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_component2_pos : compactSamplesD7Chunk021.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_component2_neg : compactSamplesD7Chunk021.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_component2 : compactSamplesD7Chunk021.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk021_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk021_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_component3_pos : compactSamplesD7Chunk021.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_component3_neg : compactSamplesD7Chunk021.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_component3 : compactSamplesD7Chunk021.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk021_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk021_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk021_checked : compactSamplesD7Chunk021.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk021_component0 compactSamplesD7Chunk021_component1 compactSamplesD7Chunk021_component2 compactSamplesD7Chunk021_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk022 : List (CompactSampleData 7) := [
  ⟨⟨![9190, 9410, 9652, 9740, 9982, 10202, 10224], 19⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_component0_pos : compactSamplesD7Chunk022.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_component0_neg : compactSamplesD7Chunk022.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_component0 : compactSamplesD7Chunk022.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk022_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk022_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_component1_pos : compactSamplesD7Chunk022.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_component1_neg : compactSamplesD7Chunk022.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_component1 : compactSamplesD7Chunk022.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk022_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk022_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_component2_pos : compactSamplesD7Chunk022.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_component2_neg : compactSamplesD7Chunk022.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_component2 : compactSamplesD7Chunk022.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk022_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk022_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_component3_pos : compactSamplesD7Chunk022.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_component3_neg : compactSamplesD7Chunk022.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_component3 : compactSamplesD7Chunk022.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk022_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk022_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk022_checked : compactSamplesD7Chunk022.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk022_component0 compactSamplesD7Chunk022_component1 compactSamplesD7Chunk022_component2 compactSamplesD7Chunk022_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk219 : List (CompactSampleData 7) := [
  ⟨⟨![11233, 11427, 11524, 11718, 13248, 13472, 13778], 24⟩, ⟨⟨29620000000, 29640000000⟩, ⟨30817777768, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28865317630⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_component0_pos : compactSamplesD7Chunk219.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_component0_neg : compactSamplesD7Chunk219.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_component0 : compactSamplesD7Chunk219.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk219_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk219_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_component1_pos : compactSamplesD7Chunk219.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_component1_neg : compactSamplesD7Chunk219.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_component1 : compactSamplesD7Chunk219.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk219_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk219_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_component2_pos : compactSamplesD7Chunk219.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_component2_neg : compactSamplesD7Chunk219.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_component2 : compactSamplesD7Chunk219.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk219_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk219_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_component3_pos : compactSamplesD7Chunk219.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_component3_neg : compactSamplesD7Chunk219.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_component3 : compactSamplesD7Chunk219.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk219_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk219_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk219_checked : compactSamplesD7Chunk219.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk219_component0 compactSamplesD7Chunk219_component1 compactSamplesD7Chunk219_component2 compactSamplesD7Chunk219_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk220 : List (CompactSampleData 7) := [
  ⟨⟨![18559, 18684, 18897, 19911, 20073, 20918, 23358], 39⟩, ⟨⟨29570000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29670000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_component0_pos : compactSamplesD7Chunk220.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_component0_neg : compactSamplesD7Chunk220.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_component0 : compactSamplesD7Chunk220.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk220_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk220_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_component1_pos : compactSamplesD7Chunk220.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_component1_neg : compactSamplesD7Chunk220.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_component1 : compactSamplesD7Chunk220.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk220_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk220_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_component2_pos : compactSamplesD7Chunk220.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_component2_neg : compactSamplesD7Chunk220.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_component2 : compactSamplesD7Chunk220.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk220_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk220_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_component3_pos : compactSamplesD7Chunk220.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_component3_neg : compactSamplesD7Chunk220.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_component3 : compactSamplesD7Chunk220.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk220_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk220_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk220_checked : compactSamplesD7Chunk220.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk220_component0 compactSamplesD7Chunk220_component1 compactSamplesD7Chunk220_component2 compactSamplesD7Chunk220_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk221 : List (CompactSampleData 7) := [
  ⟨⟨![17409, 17548, 17789, 19251, 19427, 19938, 21838], 37⟩, ⟨⟨29610000000, 29640000000⟩, ⟨30844444432, 30955555450⟩, ⟨29760000000, 29640000000⟩, ⟨29760000000, 28863770014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_component0_pos : compactSamplesD7Chunk221.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_component0_neg : compactSamplesD7Chunk221.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_component0 : compactSamplesD7Chunk221.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk221_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk221_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_component1_pos : compactSamplesD7Chunk221.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_component1_neg : compactSamplesD7Chunk221.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_component1 : compactSamplesD7Chunk221.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk221_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk221_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_component2_pos : compactSamplesD7Chunk221.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_component2_neg : compactSamplesD7Chunk221.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_component2 : compactSamplesD7Chunk221.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk221_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk221_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_component3_pos : compactSamplesD7Chunk221.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_component3_neg : compactSamplesD7Chunk221.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_component3 : compactSamplesD7Chunk221.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk221_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk221_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk221_checked : compactSamplesD7Chunk221.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk221_component0 compactSamplesD7Chunk221_component1 compactSamplesD7Chunk221_component2 compactSamplesD7Chunk221_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk222 : List (CompactSampleData 7) := [
  ⟨⟨![14634, 14877, 15090, 15678, 15840, 16722, 18759], 31⟩, ⟨⟨29610000000, 29640000000⟩, ⟨30853333320, 30955555450⟩, ⟨29760000000, 29650000000⟩, ⟨29760000000, 28863254142⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_component0_pos : compactSamplesD7Chunk222.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_component0_neg : compactSamplesD7Chunk222.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_component0 : compactSamplesD7Chunk222.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk222_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk222_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_component1_pos : compactSamplesD7Chunk222.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_component1_neg : compactSamplesD7Chunk222.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_component1 : compactSamplesD7Chunk222.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk222_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk222_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_component2_pos : compactSamplesD7Chunk222.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_component2_neg : compactSamplesD7Chunk222.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_component2 : compactSamplesD7Chunk222.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk222_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk222_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_component3_pos : compactSamplesD7Chunk222.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_component3_neg : compactSamplesD7Chunk222.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_component3 : compactSamplesD7Chunk222.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk222_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk222_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk222_checked : compactSamplesD7Chunk222.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk222_component0 compactSamplesD7Chunk222_component1 compactSamplesD7Chunk222_component2 compactSamplesD7Chunk222_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk223 : List (CompactSampleData 7) := [
  ⟨⟨![14229, 14347, 14619, 15082, 15244, 16228, 18251], 30⟩, ⟨⟨29650000000, 29640000000⟩, ⟨30893333320, 30955555450⟩, ⟨29760000000, 29630000000⟩, ⟨29760000000, 28858293826⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_component0_pos : compactSamplesD7Chunk223.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_component0_neg : compactSamplesD7Chunk223.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_component0 : compactSamplesD7Chunk223.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk223_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk223_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_component1_pos : compactSamplesD7Chunk223.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_component1_neg : compactSamplesD7Chunk223.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_component1 : compactSamplesD7Chunk223.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk223_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk223_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_component2_pos : compactSamplesD7Chunk223.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_component2_neg : compactSamplesD7Chunk223.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_component2 : compactSamplesD7Chunk223.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk223_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk223_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_component3_pos : compactSamplesD7Chunk223.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_component3_neg : compactSamplesD7Chunk223.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_component3 : compactSamplesD7Chunk223.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk223_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk223_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk223_checked : compactSamplesD7Chunk223.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk223_component0 compactSamplesD7Chunk223_component1 compactSamplesD7Chunk223_component2 compactSamplesD7Chunk223_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk224 : List (CompactSampleData 7) := [
  ⟨⟨![15834, 15952, 16011, 16474, 16636, 17722, 20171], 33⟩, ⟨⟨29690000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29610000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_component0_pos : compactSamplesD7Chunk224.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_component0_neg : compactSamplesD7Chunk224.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_component0 : compactSamplesD7Chunk224.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk224_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk224_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_component1_pos : compactSamplesD7Chunk224.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_component1_neg : compactSamplesD7Chunk224.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_component1 : compactSamplesD7Chunk224.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk224_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk224_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_component2_pos : compactSamplesD7Chunk224.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_component2_neg : compactSamplesD7Chunk224.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_component2 : compactSamplesD7Chunk224.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk224_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk224_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_component3_pos : compactSamplesD7Chunk224.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_component3_neg : compactSamplesD7Chunk224.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_component3 : compactSamplesD7Chunk224.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk224_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk224_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk224_checked : compactSamplesD7Chunk224.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk224_component0 compactSamplesD7Chunk224_component1 compactSamplesD7Chunk224_component2 compactSamplesD7Chunk224_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk225 : List (CompactSampleData 7) := [
  ⟨⟨![10267, 10385, 10775, 10988, 11150, 12004, 13631], 22⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30893333320, 30955555450⟩, ⟨29760000000, 29680000000⟩, ⟨29760000000, 28858293826⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_component0_pos : compactSamplesD7Chunk225.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_component0_neg : compactSamplesD7Chunk225.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_component0 : compactSamplesD7Chunk225.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk225_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk225_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_component1_pos : compactSamplesD7Chunk225.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_component1_neg : compactSamplesD7Chunk225.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_component1 : compactSamplesD7Chunk225.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk225_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk225_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_component2_pos : compactSamplesD7Chunk225.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_component2_neg : compactSamplesD7Chunk225.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_component2 : compactSamplesD7Chunk225.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk225_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk225_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_component3_pos : compactSamplesD7Chunk225.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_component3_neg : compactSamplesD7Chunk225.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_component3 : compactSamplesD7Chunk225.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk225_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk225_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk225_checked : compactSamplesD7Chunk225.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk225_component0 compactSamplesD7Chunk225_component1 compactSamplesD7Chunk225_component2 compactSamplesD7Chunk225_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk226 : List (CompactSampleData 7) := [
  ⟨⟨![11872, 11990, 12167, 12380, 12542, 13498, 15551], 25⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29660000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_component0_pos : compactSamplesD7Chunk226.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_component0_neg : compactSamplesD7Chunk226.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_component0 : compactSamplesD7Chunk226.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk226_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk226_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_component1_pos : compactSamplesD7Chunk226.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_component1_neg : compactSamplesD7Chunk226.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_component1 : compactSamplesD7Chunk226.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk226_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk226_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_component2_pos : compactSamplesD7Chunk226.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_component2_neg : compactSamplesD7Chunk226.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_component2 : compactSamplesD7Chunk226.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk226_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk226_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_component3_pos : compactSamplesD7Chunk226.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_component3_neg : compactSamplesD7Chunk226.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_component3 : compactSamplesD7Chunk226.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk226_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk226_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk226_checked : compactSamplesD7Chunk226.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk226_component0 compactSamplesD7Chunk226_component1 compactSamplesD7Chunk226_component2 compactSamplesD7Chunk226_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk227 : List (CompactSampleData 7) := [
  ⟨⟨![13205, 13536, 13654, 13867, 14029, 14920, 17589], 28⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29710000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_component0_pos : compactSamplesD7Chunk227.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_component0_neg : compactSamplesD7Chunk227.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_component0 : compactSamplesD7Chunk227.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk227_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk227_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_component1_pos : compactSamplesD7Chunk227.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_component1_neg : compactSamplesD7Chunk227.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_component1 : compactSamplesD7Chunk227.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk227_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk227_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_component2_pos : compactSamplesD7Chunk227.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_component2_neg : compactSamplesD7Chunk227.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_component2 : compactSamplesD7Chunk227.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk227_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk227_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_component3_pos : compactSamplesD7Chunk227.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_component3_neg : compactSamplesD7Chunk227.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_component3 : compactSamplesD7Chunk227.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk227_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk227_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk227_checked : compactSamplesD7Chunk227.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk227_component0 compactSamplesD7Chunk227_component1 compactSamplesD7Chunk227_component2 compactSamplesD7Chunk227_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk228 : List (CompactSampleData 7) := [
  ⟨⟨![12277, 12490, 12608, 12821, 12983, 13744, 16677], 26⟩, ⟨⟨29540000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29760000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_component0_pos : compactSamplesD7Chunk228.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_component0_neg : compactSamplesD7Chunk228.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_component0 : compactSamplesD7Chunk228.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk228_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk228_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_component1_pos : compactSamplesD7Chunk228.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_component1_neg : compactSamplesD7Chunk228.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_component1 : compactSamplesD7Chunk228.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk228_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk228_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_component2_pos : compactSamplesD7Chunk228.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_component2_neg : compactSamplesD7Chunk228.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_component2 : compactSamplesD7Chunk228.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk228_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk228_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_component3_pos : compactSamplesD7Chunk228.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_component3_neg : compactSamplesD7Chunk228.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_component3 : compactSamplesD7Chunk228.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk228_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk228_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk228_checked : compactSamplesD7Chunk228.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk228_component0 compactSamplesD7Chunk228_component1 compactSamplesD7Chunk228_component2 compactSamplesD7Chunk228_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk229 : List (CompactSampleData 7) := [
  ⟨⟨![8759, 8796, 8833, 8870, 8944, 10262, 10336], 18⟩, ⟨⟨24590000000, 24890000000⟩, ⟨25519999992, 25853333242⟩, ⟨24833333330, 24800000000⟩, ⟨24800000000, 24103650910⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_component0_pos : compactSamplesD7Chunk229.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_component0_neg : compactSamplesD7Chunk229.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_component0 : compactSamplesD7Chunk229.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk229_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk229_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_component1_pos : compactSamplesD7Chunk229.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_component1_neg : compactSamplesD7Chunk229.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_component1 : compactSamplesD7Chunk229.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk229_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk229_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_component2_pos : compactSamplesD7Chunk229.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_component2_neg : compactSamplesD7Chunk229.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_component2 : compactSamplesD7Chunk229.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk229_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk229_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_component3_pos : compactSamplesD7Chunk229.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_component3_neg : compactSamplesD7Chunk229.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_component3 : compactSamplesD7Chunk229.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk229_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk229_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk229_checked : compactSamplesD7Chunk229.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk229_component0 compactSamplesD7Chunk229_component1 compactSamplesD7Chunk229_component2 compactSamplesD7Chunk229_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk230 : List (CompactSampleData 7) := [
  ⟨⟨![7256, 7293, 7330, 7404, 7478, 8564, 8675], 15⟩, ⟨⟨24630000000, 24890000000⟩, ⟨25551111104, 25853333242⟩, ⟨24833333330, 24780000000⟩, ⟨24800000000, 24098690594⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_component0_pos : compactSamplesD7Chunk230.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_component0_neg : compactSamplesD7Chunk230.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_component0 : compactSamplesD7Chunk230.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk230_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk230_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_component1_pos : compactSamplesD7Chunk230.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_component1_neg : compactSamplesD7Chunk230.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_component1 : compactSamplesD7Chunk230.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk230_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk230_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_component2_pos : compactSamplesD7Chunk230.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_component2_neg : compactSamplesD7Chunk230.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_component2 : compactSamplesD7Chunk230.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk230_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk230_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_component3_pos : compactSamplesD7Chunk230.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_component3_neg : compactSamplesD7Chunk230.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_component3 : compactSamplesD7Chunk230.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk230_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk230_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk230_checked : compactSamplesD7Chunk230.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk230_component0 compactSamplesD7Chunk230_component1 compactSamplesD7Chunk230_component2 compactSamplesD7Chunk230_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk231 : List (CompactSampleData 7) := [
  ⟨⟨![6254, 6291, 6328, 6476, 6550, 7432, 7469], 13⟩, ⟨⟨24670000000, 24890000000⟩, ⟨25582222216, 25853333242⟩, ⟨24833333330, 24760000000⟩, ⟨24800000000, 24093730278⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_component0_pos : compactSamplesD7Chunk231.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_component0_neg : compactSamplesD7Chunk231.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_component0 : compactSamplesD7Chunk231.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk231_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk231_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_component1_pos : compactSamplesD7Chunk231.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_component1_neg : compactSamplesD7Chunk231.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_component1 : compactSamplesD7Chunk231.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk231_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk231_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_component2_pos : compactSamplesD7Chunk231.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_component2_neg : compactSamplesD7Chunk231.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_component2 : compactSamplesD7Chunk231.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk231_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk231_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_component3_pos : compactSamplesD7Chunk231.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_component3_neg : compactSamplesD7Chunk231.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_component3 : compactSamplesD7Chunk231.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk231_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk231_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk231_checked : compactSamplesD7Chunk231.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk231_component0 compactSamplesD7Chunk231_component1 compactSamplesD7Chunk231_component2 compactSamplesD7Chunk231_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk232 : List (CompactSampleData 7) := [
  ⟨⟨![8184, 8221, 8332, 8369, 8517, 9696, 9881], 17⟩, ⟨⟨24670000000, 24890000000⟩, ⟨25582222216, 25853333242⟩, ⟨24833333330, 24760000000⟩, ⟨24800000000, 24093730278⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_component0_pos : compactSamplesD7Chunk232.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_component0_neg : compactSamplesD7Chunk232.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_component0 : compactSamplesD7Chunk232.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk232_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk232_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_component1_pos : compactSamplesD7Chunk232.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_component1_neg : compactSamplesD7Chunk232.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_component1 : compactSamplesD7Chunk232.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk232_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk232_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_component2_pos : compactSamplesD7Chunk232.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_component2_neg : compactSamplesD7Chunk232.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_component2 : compactSamplesD7Chunk232.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk232_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk232_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_component3_pos : compactSamplesD7Chunk232.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_component3_neg : compactSamplesD7Chunk232.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_component3 : compactSamplesD7Chunk232.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk232_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk232_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk232_checked : compactSamplesD7Chunk232.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk232_component0 compactSamplesD7Chunk232_component1 compactSamplesD7Chunk232_component2 compactSamplesD7Chunk232_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk233 : List (CompactSampleData 7) := [
  ⟨⟨![7182, 7219, 7330, 7441, 7589, 8564, 8675], 15⟩, ⟨⟨24710000000, 24890000000⟩, ⟨25613333328, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24088769962⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_component0_pos : compactSamplesD7Chunk233.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_component0_neg : compactSamplesD7Chunk233.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_component0 : compactSamplesD7Chunk233.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk233_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk233_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_component1_pos : compactSamplesD7Chunk233.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_component1_neg : compactSamplesD7Chunk233.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_component1 : compactSamplesD7Chunk233.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk233_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk233_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_component2_pos : compactSamplesD7Chunk233.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_component2_neg : compactSamplesD7Chunk233.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_component2 : compactSamplesD7Chunk233.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk233_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk233_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_component3_pos : compactSamplesD7Chunk233.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_component3_neg : compactSamplesD7Chunk233.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_component3 : compactSamplesD7Chunk233.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk233_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk233_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk233_checked : compactSamplesD7Chunk233.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk233_component0 compactSamplesD7Chunk233_component1 compactSamplesD7Chunk233_component2 compactSamplesD7Chunk233_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk234 : List (CompactSampleData 7) := [
  ⟨⟨![6681, 6718, 6866, 6940, 7125, 7998, 8072], 14⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25644444440, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24083809646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_component0_pos : compactSamplesD7Chunk234.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_component0_neg : compactSamplesD7Chunk234.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_component0 : compactSamplesD7Chunk234.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk234_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk234_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_component1_pos : compactSamplesD7Chunk234.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_component1_neg : compactSamplesD7Chunk234.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_component1 : compactSamplesD7Chunk234.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk234_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk234_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_component2_pos : compactSamplesD7Chunk234.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_component2_neg : compactSamplesD7Chunk234.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_component2 : compactSamplesD7Chunk234.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk234_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk234_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_component3_pos : compactSamplesD7Chunk234.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_component3_neg : compactSamplesD7Chunk234.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_component3 : compactSamplesD7Chunk234.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk234_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk234_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk234_checked : compactSamplesD7Chunk234.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk234_component0 compactSamplesD7Chunk234_component1 compactSamplesD7Chunk234_component2 compactSamplesD7Chunk234_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk235 : List (CompactSampleData 7) := [
  ⟨⟨![7182, 7219, 7367, 7404, 7478, 8564, 8786], 15⟩, ⟨⟨24710000000, 24890000000⟩, ⟨25613333328, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24088769962⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_component0_pos : compactSamplesD7Chunk235.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_component0_neg : compactSamplesD7Chunk235.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_component0 : compactSamplesD7Chunk235.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk235_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk235_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_component1_pos : compactSamplesD7Chunk235.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_component1_neg : compactSamplesD7Chunk235.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_component1 : compactSamplesD7Chunk235.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk235_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk235_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_component2_pos : compactSamplesD7Chunk235.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_component2_neg : compactSamplesD7Chunk235.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_component2 : compactSamplesD7Chunk235.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk235_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk235_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_component3_pos : compactSamplesD7Chunk235.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_component3_neg : compactSamplesD7Chunk235.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_component3 : compactSamplesD7Chunk235.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk235_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk235_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk235_checked : compactSamplesD7Chunk235.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk235_component0 compactSamplesD7Chunk235_component1 compactSamplesD7Chunk235_component2 compactSamplesD7Chunk235_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk236 : List (CompactSampleData 7) := [
  ⟨⟨![6180, 6217, 6365, 6476, 6550, 7432, 7580], 13⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25644444440, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24083809646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_component0_pos : compactSamplesD7Chunk236.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_component0_neg : compactSamplesD7Chunk236.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_component0 : compactSamplesD7Chunk236.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk236_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk236_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_component1_pos : compactSamplesD7Chunk236.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_component1_neg : compactSamplesD7Chunk236.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_component1 : compactSamplesD7Chunk236.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk236_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk236_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_component2_pos : compactSamplesD7Chunk236.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_component2_neg : compactSamplesD7Chunk236.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_component2 : compactSamplesD7Chunk236.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk236_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk236_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_component3_pos : compactSamplesD7Chunk236.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_component3_neg : compactSamplesD7Chunk236.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_component3 : compactSamplesD7Chunk236.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk236_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk236_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk236_checked : compactSamplesD7Chunk236.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk236_component0 compactSamplesD7Chunk236_component1 compactSamplesD7Chunk236_component2 compactSamplesD7Chunk236_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk237 : List (CompactSampleData 7) := [
  ⟨⟨![5679, 5716, 5901, 5975, 6086, 6866, 6977], 12⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_component0_pos : compactSamplesD7Chunk237.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_component0_neg : compactSamplesD7Chunk237.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_component0 : compactSamplesD7Chunk237.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk237_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk237_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_component1_pos : compactSamplesD7Chunk237.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_component1_neg : compactSamplesD7Chunk237.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_component1 : compactSamplesD7Chunk237.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk237_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk237_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_component2_pos : compactSamplesD7Chunk237.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_component2_neg : compactSamplesD7Chunk237.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_component2 : compactSamplesD7Chunk237.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk237_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk237_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_component3_pos : compactSamplesD7Chunk237.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_component3_neg : compactSamplesD7Chunk237.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_component3 : compactSamplesD7Chunk237.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk237_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk237_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk237_checked : compactSamplesD7Chunk237.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk237_component0 compactSamplesD7Chunk237_component1 compactSamplesD7Chunk237_component2 compactSamplesD7Chunk237_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk238 : List (CompactSampleData 7) := [
  ⟨⟨![4677, 4714, 4973, 5047, 5084, 5734, 5771], 10⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_component0_pos : compactSamplesD7Chunk238.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_component0_neg : compactSamplesD7Chunk238.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_component0 : compactSamplesD7Chunk238.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk238_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk238_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_component1_pos : compactSamplesD7Chunk238.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_component1_neg : compactSamplesD7Chunk238.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_component1 : compactSamplesD7Chunk238.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk238_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk238_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_component2_pos : compactSamplesD7Chunk238.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_component2_neg : compactSamplesD7Chunk238.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_component2 : compactSamplesD7Chunk238.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk238_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk238_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_component3_pos : compactSamplesD7Chunk238.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_component3_neg : compactSamplesD7Chunk238.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_component3 : compactSamplesD7Chunk238.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk238_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk238_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk238_checked : compactSamplesD7Chunk238.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk238_component0 compactSamplesD7Chunk238_component1 compactSamplesD7Chunk238_component2 compactSamplesD7Chunk238_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk023 : List (CompactSampleData 7) := [
  ⟨⟨![14852, 15141, 15920, 16054, 16099, 16388, 17146], 31⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_component0_pos : compactSamplesD7Chunk023.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_component0_neg : compactSamplesD7Chunk023.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_component0 : compactSamplesD7Chunk023.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk023_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk023_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_component1_pos : compactSamplesD7Chunk023.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_component1_neg : compactSamplesD7Chunk023.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_component1 : compactSamplesD7Chunk023.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk023_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk023_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_component2_pos : compactSamplesD7Chunk023.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_component2_neg : compactSamplesD7Chunk023.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_component2 : compactSamplesD7Chunk023.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk023_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk023_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_component3_pos : compactSamplesD7Chunk023.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_component3_neg : compactSamplesD7Chunk023.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_component3 : compactSamplesD7Chunk023.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk023_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk023_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk023_checked : compactSamplesD7Chunk023.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk023_component0 compactSamplesD7Chunk023_component1 compactSamplesD7Chunk023_component2 compactSamplesD7Chunk023_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk024 : List (CompactSampleData 7) := [
  ⟨⟨![14785, 15074, 15853, 16121, 16166, 16455, 17146], 31⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_component0_pos : compactSamplesD7Chunk024.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_component0_neg : compactSamplesD7Chunk024.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_component0 : compactSamplesD7Chunk024.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk024_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk024_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_component1_pos : compactSamplesD7Chunk024.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_component1_neg : compactSamplesD7Chunk024.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_component1 : compactSamplesD7Chunk024.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk024_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk024_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_component2_pos : compactSamplesD7Chunk024.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_component2_neg : compactSamplesD7Chunk024.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_component2 : compactSamplesD7Chunk024.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk024_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk024_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_component3_pos : compactSamplesD7Chunk024.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_component3_neg : compactSamplesD7Chunk024.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_component3 : compactSamplesD7Chunk024.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk024_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk024_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk024_checked : compactSamplesD7Chunk024.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk024_component0 compactSamplesD7Chunk024_component1 compactSamplesD7Chunk024_component2 compactSamplesD7Chunk024_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk239 : List (CompactSampleData 7) := [
  ⟨⟨![8611, 8722, 8796, 8833, 9055, 10262, 10521], 18⟩, ⟨⟨24710000000, 24890000000⟩, ⟨25613333328, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24088769962⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_component0_pos : compactSamplesD7Chunk239.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_component0_neg : compactSamplesD7Chunk239.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_component0 : compactSamplesD7Chunk239.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk239_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk239_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_component1_pos : compactSamplesD7Chunk239.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_component1_neg : compactSamplesD7Chunk239.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_component1 : compactSamplesD7Chunk239.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk239_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk239_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_component2_pos : compactSamplesD7Chunk239.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_component2_neg : compactSamplesD7Chunk239.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_component2 : compactSamplesD7Chunk239.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk239_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk239_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_component3_pos : compactSamplesD7Chunk239.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_component3_neg : compactSamplesD7Chunk239.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_component3 : compactSamplesD7Chunk239.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk239_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk239_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk239_checked : compactSamplesD7Chunk239.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk239_component0 compactSamplesD7Chunk239_component1 compactSamplesD7Chunk239_component2 compactSamplesD7Chunk239_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk240 : List (CompactSampleData 7) := [
  ⟨⟨![7609, 7720, 7794, 7905, 8127, 9130, 9315], 16⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25644444440, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24083809646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_component0_pos : compactSamplesD7Chunk240.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_component0_neg : compactSamplesD7Chunk240.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_component0 : compactSamplesD7Chunk240.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk240_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk240_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_component1_pos : compactSamplesD7Chunk240.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_component1_neg : compactSamplesD7Chunk240.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_component1 : compactSamplesD7Chunk240.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk240_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk240_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_component2_pos : compactSamplesD7Chunk240.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_component2_neg : compactSamplesD7Chunk240.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_component2 : compactSamplesD7Chunk240.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk240_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk240_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_component3_pos : compactSamplesD7Chunk240.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_component3_neg : compactSamplesD7Chunk240.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_component3 : compactSamplesD7Chunk240.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk240_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk240_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk240_checked : compactSamplesD7Chunk240.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk240_component0 compactSamplesD7Chunk240_component1 compactSamplesD7Chunk240_component2 compactSamplesD7Chunk240_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk241 : List (CompactSampleData 7) := [
  ⟨⟨![7108, 7219, 7330, 7404, 7663, 8564, 8712], 15⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_component0_pos : compactSamplesD7Chunk241.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_component0_neg : compactSamplesD7Chunk241.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_component0 : compactSamplesD7Chunk241.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk241_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk241_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_component1_pos : compactSamplesD7Chunk241.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_component1_neg : compactSamplesD7Chunk241.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_component1 : compactSamplesD7Chunk241.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk241_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk241_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_component2_pos : compactSamplesD7Chunk241.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_component2_neg : compactSamplesD7Chunk241.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_component2 : compactSamplesD7Chunk241.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk241_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk241_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_component3_pos : compactSamplesD7Chunk241.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_component3_neg : compactSamplesD7Chunk241.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_component3 : compactSamplesD7Chunk241.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk241_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk241_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk241_checked : compactSamplesD7Chunk241.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk241_component0 compactSamplesD7Chunk241_component1 compactSamplesD7Chunk241_component2 compactSamplesD7Chunk241_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk242 : List (CompactSampleData 7) := [
  ⟨⟨![7609, 7720, 7831, 7868, 8016, 9130, 9426], 16⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25644444440, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24083809646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_component0_pos : compactSamplesD7Chunk242.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_component0_neg : compactSamplesD7Chunk242.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_component0 : compactSamplesD7Chunk242.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk242_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk242_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_component1_pos : compactSamplesD7Chunk242.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_component1_neg : compactSamplesD7Chunk242.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_component1 : compactSamplesD7Chunk242.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk242_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk242_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_component2_pos : compactSamplesD7Chunk242.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_component2_neg : compactSamplesD7Chunk242.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_component2 : compactSamplesD7Chunk242.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk242_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk242_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_component3_pos : compactSamplesD7Chunk242.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_component3_neg : compactSamplesD7Chunk242.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_component3 : compactSamplesD7Chunk242.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk242_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk242_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk242_checked : compactSamplesD7Chunk242.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk242_component0 compactSamplesD7Chunk242_component1 compactSamplesD7Chunk242_component2 compactSamplesD7Chunk242_component3

end Goldbach.DS6.Finite

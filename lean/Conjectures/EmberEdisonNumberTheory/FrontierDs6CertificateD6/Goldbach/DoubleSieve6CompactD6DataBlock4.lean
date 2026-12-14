import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SamplePoint

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD6DataBlock4 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk209 : List (CompactSampleData 6) := [
  ⟨⟨![6886, 7094, 8160, 8264, 9258, 10738], 14⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![5958, 6166, 6880, 6984, 7513, 9699], 12⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4803333334, 4730666680⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_component0_pos : compactSamplesD6Chunk209.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_component0_neg : compactSamplesD6Chunk209.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_component0 : compactSamplesD6Chunk209.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk209_component0_pos compactSamplesD6Chunk209_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_component1_pos : compactSamplesD6Chunk209.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_component1_neg : compactSamplesD6Chunk209.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_component1 : compactSamplesD6Chunk209.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk209_component1_pos compactSamplesD6Chunk209_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_component2_pos : compactSamplesD6Chunk209.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_component2_neg : compactSamplesD6Chunk209.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_component2 : compactSamplesD6Chunk209.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk209_component2_pos compactSamplesD6Chunk209_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_component3_pos : compactSamplesD6Chunk209.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_component3_neg : compactSamplesD6Chunk209.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_component3 : compactSamplesD6Chunk209.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk209_component3_pos compactSamplesD6Chunk209_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk209_checked : compactSamplesD6Chunk209.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk209_component0 compactSamplesD6Chunk209_component1 compactSamplesD6Chunk209_component2 compactSamplesD6Chunk209_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk210 : List (CompactSampleData 6) := [
  ⟨⟨![3786, 4119, 4602, 4787, 5716, 5790], 8⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![6613, 7194, 8016, 8640, 9569, 10368], 14⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_component0_pos : compactSamplesD6Chunk210.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_component0_neg : compactSamplesD6Chunk210.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_component0 : compactSamplesD6Chunk210.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk210_component0_pos compactSamplesD6Chunk210_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_component1_pos : compactSamplesD6Chunk210.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_component1_neg : compactSamplesD6Chunk210.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_component1 : compactSamplesD6Chunk210.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk210_component1_pos compactSamplesD6Chunk210_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_component2_pos : compactSamplesD6Chunk210.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_component2_neg : compactSamplesD6Chunk210.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_component2 : compactSamplesD6Chunk210.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk210_component2_pos compactSamplesD6Chunk210_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_component3_pos : compactSamplesD6Chunk210.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_component3_neg : compactSamplesD6Chunk210.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_component3 : compactSamplesD6Chunk210.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk210_component3_pos compactSamplesD6Chunk210_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk210_checked : compactSamplesD6Chunk210.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk210_component0 compactSamplesD6Chunk210_component1 compactSamplesD6Chunk210_component2 compactSamplesD6Chunk210_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk211 : List (CompactSampleData 6) := [
  ⟨⟨![5289, 5474, 6300, 6744, 7841, 7952], 11⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![8508, 9112, 10382, 11046, 11681, 14071], 18⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_component0_pos : compactSamplesD6Chunk211.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_component0_neg : compactSamplesD6Chunk211.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_component0 : compactSamplesD6Chunk211.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk211_component0_pos compactSamplesD6Chunk211_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_component1_pos : compactSamplesD6Chunk211.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_component1_neg : compactSamplesD6Chunk211.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_component1 : compactSamplesD6Chunk211.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk211_component1_pos compactSamplesD6Chunk211_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_component2_pos : compactSamplesD6Chunk211.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_component2_neg : compactSamplesD6Chunk211.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_component2 : compactSamplesD6Chunk211.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk211_component2_pos compactSamplesD6Chunk211_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_component3_pos : compactSamplesD6Chunk211.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_component3_neg : compactSamplesD6Chunk211.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_component3 : compactSamplesD6Chunk211.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk211_component3_pos compactSamplesD6Chunk211_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk211_checked : compactSamplesD6Chunk211.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk211_component0 compactSamplesD6Chunk211_component1 compactSamplesD6Chunk211_component2 compactSamplesD6Chunk211_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk212 : List (CompactSampleData 6) := [
  ⟨⟨![4790, 5146, 5688, 5950, 6306, 8120], 10⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4790000000⟩, ⟨4803333334, 4735626996⟩⟩⟩,
  ⟨⟨![3860, 4156, 4602, 4750, 5679, 5753], 8⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_component0_pos : compactSamplesD6Chunk212.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_component0_neg : compactSamplesD6Chunk212.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_component0 : compactSamplesD6Chunk212.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk212_component0_pos compactSamplesD6Chunk212_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_component1_pos : compactSamplesD6Chunk212.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_component1_neg : compactSamplesD6Chunk212.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_component1 : compactSamplesD6Chunk212.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk212_component1_pos compactSamplesD6Chunk212_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_component2_pos : compactSamplesD6Chunk212.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_component2_neg : compactSamplesD6Chunk212.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_component2 : compactSamplesD6Chunk212.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk212_component2_pos compactSamplesD6Chunk212_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_component3_pos : compactSamplesD6Chunk212.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_component3_neg : compactSamplesD6Chunk212.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_component3 : compactSamplesD6Chunk212.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk212_component3_pos compactSamplesD6Chunk212_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk212_checked : compactSamplesD6Chunk212.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk212_component0 compactSamplesD6Chunk212_component1 compactSamplesD6Chunk212_component2 compactSamplesD6Chunk212_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk213 : List (CompactSampleData 6) := [
  ⟨⟨![6232, 6785, 7450, 7954, 8827, 9552], 13⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![4435, 4583, 5168, 5427, 6375, 6412], 9⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_component0_pos : compactSamplesD6Chunk213.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_component0_neg : compactSamplesD6Chunk213.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_component0 : compactSamplesD6Chunk213.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk213_component0_pos compactSamplesD6Chunk213_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_component1_pos : compactSamplesD6Chunk213.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_component1_neg : compactSamplesD6Chunk213.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_component1 : compactSamplesD6Chunk213.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk213_component1_pos compactSamplesD6Chunk213_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_component2_pos : compactSamplesD6Chunk213.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_component2_neg : compactSamplesD6Chunk213.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_component2 : compactSamplesD6Chunk213.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk213_component2_pos compactSamplesD6Chunk213_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_component3_pos : compactSamplesD6Chunk213.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_component3_neg : compactSamplesD6Chunk213.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_component3 : compactSamplesD6Chunk213.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk213_component3_pos compactSamplesD6Chunk213_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk213_checked : compactSamplesD6Chunk213.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk213_component0 compactSamplesD6Chunk213_component1 compactSamplesD6Chunk213_component2 compactSamplesD6Chunk213_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk214 : List (CompactSampleData 6) := [
  ⟨⟨![8705, 9323, 10416, 10895, 11660, 13801], 18⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![5906, 6267, 6854, 7088, 7500, 9585], 12⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4803333334, 4730666680⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_component0_pos : compactSamplesD6Chunk214.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_component0_neg : compactSamplesD6Chunk214.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_component0 : compactSamplesD6Chunk214.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk214_component0_pos compactSamplesD6Chunk214_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_component1_pos : compactSamplesD6Chunk214.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_component1_neg : compactSamplesD6Chunk214.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_component1 : compactSamplesD6Chunk214.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk214_component1_pos compactSamplesD6Chunk214_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_component2_pos : compactSamplesD6Chunk214.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_component2_neg : compactSamplesD6Chunk214.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_component2 : compactSamplesD6Chunk214.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk214_component2_pos compactSamplesD6Chunk214_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_component3_pos : compactSamplesD6Chunk214.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_component3_neg : compactSamplesD6Chunk214.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_component3 : compactSamplesD6Chunk214.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk214_component3_pos compactSamplesD6Chunk214_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk214_checked : compactSamplesD6Chunk214.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk214_component0 compactSamplesD6Chunk214_component1 compactSamplesD6Chunk214_component2 compactSamplesD6Chunk214_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk215 : List (CompactSampleData 6) := [
  ⟨⟨![5173, 6134, 6833, 6925, 7139, 7396], 11⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![10035, 11580, 12447, 12761, 14098, 14679], 21⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_component0_pos : compactSamplesD6Chunk215.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_component0_neg : compactSamplesD6Chunk215.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_component0 : compactSamplesD6Chunk215.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk215_component0_pos compactSamplesD6Chunk215_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_component1_pos : compactSamplesD6Chunk215.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_component1_neg : compactSamplesD6Chunk215.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_component1 : compactSamplesD6Chunk215.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk215_component1_pos compactSamplesD6Chunk215_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_component2_pos : compactSamplesD6Chunk215.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_component2_neg : compactSamplesD6Chunk215.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_component2 : compactSamplesD6Chunk215.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk215_component2_pos compactSamplesD6Chunk215_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_component3_pos : compactSamplesD6Chunk215.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_component3_neg : compactSamplesD6Chunk215.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_component3 : compactSamplesD6Chunk215.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk215_component3_pos compactSamplesD6Chunk215_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk215_checked : compactSamplesD6Chunk215.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk215_component0 compactSamplesD6Chunk215_component1 compactSamplesD6Chunk215_component2 compactSamplesD6Chunk215_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk216 : List (CompactSampleData 6) := [
  ⟨⟨![8555, 9826, 10461, 11059, 11773, 13126], 18⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![10588, 11828, 12867, 13202, 14202, 16513], 22⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_component0_pos : compactSamplesD6Chunk216.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_component0_neg : compactSamplesD6Chunk216.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_component0 : compactSamplesD6Chunk216.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk216_component0_pos compactSamplesD6Chunk216_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_component1_pos : compactSamplesD6Chunk216.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_component1_neg : compactSamplesD6Chunk216.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_component1 : compactSamplesD6Chunk216.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk216_component1_pos compactSamplesD6Chunk216_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_component2_pos : compactSamplesD6Chunk216.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_component2_neg : compactSamplesD6Chunk216.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_component2 : compactSamplesD6Chunk216.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk216_component2_pos compactSamplesD6Chunk216_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_component3_pos : compactSamplesD6Chunk216.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_component3_neg : compactSamplesD6Chunk216.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_component3 : compactSamplesD6Chunk216.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk216_component3_pos compactSamplesD6Chunk216_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk216_checked : compactSamplesD6Chunk216.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk216_component0 compactSamplesD6Chunk216_component1 compactSamplesD6Chunk216_component2 compactSamplesD6Chunk216_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk217 : List (CompactSampleData 6) := [
  ⟨⟨![7846, 8784, 9152, 9310, 10078, 12430], 16⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4803333334, 4730666680⟩⟩⟩,
  ⟨⟨![6149, 6545, 7524, 8380, 8641, 9561], 13⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_component0_pos : compactSamplesD6Chunk217.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_component0_neg : compactSamplesD6Chunk217.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_component0 : compactSamplesD6Chunk217.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk217_component0_pos compactSamplesD6Chunk217_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_component1_pos : compactSamplesD6Chunk217.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_component1_neg : compactSamplesD6Chunk217.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_component1 : compactSamplesD6Chunk217.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk217_component1_pos compactSamplesD6Chunk217_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_component2_pos : compactSamplesD6Chunk217.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_component2_neg : compactSamplesD6Chunk217.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_component2 : compactSamplesD6Chunk217.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk217_component2_pos compactSamplesD6Chunk217_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_component3_pos : compactSamplesD6Chunk217.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_component3_neg : compactSamplesD6Chunk217.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_component3 : compactSamplesD6Chunk217.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk217_component3_pos compactSamplesD6Chunk217_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk217_checked : compactSamplesD6Chunk217.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk217_component0 compactSamplesD6Chunk217_component1 compactSamplesD6Chunk217_component2 compactSamplesD6Chunk217_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk218 : List (CompactSampleData 6) := [
  ⟨⟨![10504, 10874, 12822, 14470, 15047, 15483], 22⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![8155, 8357, 9876, 10776, 11009, 13027], 17⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_component0_pos : compactSamplesD6Chunk218.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_component0_neg : compactSamplesD6Chunk218.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_component0 : compactSamplesD6Chunk218.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk218_component0_pos compactSamplesD6Chunk218_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_component1_pos : compactSamplesD6Chunk218.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_component1_neg : compactSamplesD6Chunk218.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_component1 : compactSamplesD6Chunk218.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk218_component1_pos compactSamplesD6Chunk218_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_component2_pos : compactSamplesD6Chunk218.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_component2_neg : compactSamplesD6Chunk218.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_component2 : compactSamplesD6Chunk218.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk218_component2_pos compactSamplesD6Chunk218_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_component3_pos : compactSamplesD6Chunk218.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_component3_neg : compactSamplesD6Chunk218.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_component3 : compactSamplesD6Chunk218.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk218_component3_pos compactSamplesD6Chunk218_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk218_checked : compactSamplesD6Chunk218.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk218_component0 compactSamplesD6Chunk218_component1 compactSamplesD6Chunk218_component2 compactSamplesD6Chunk218_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk219 : List (CompactSampleData 6) := [
  ⟨⟨![2971, 2999, 3410, 3667, 3695, 4858], 6⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4800000000⟩, ⟨4803333334, 4735626996⟩⟩⟩,
  ⟨⟨![6306, 6711, 7524, 8260, 8595, 9404], 13⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_component0_pos : compactSamplesD6Chunk219.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_component0_neg : compactSamplesD6Chunk219.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_component0 : compactSamplesD6Chunk219.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk219_component0_pos compactSamplesD6Chunk219_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_component1_pos : compactSamplesD6Chunk219.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_component1_neg : compactSamplesD6Chunk219.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_component1 : compactSamplesD6Chunk219.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk219_component1_pos compactSamplesD6Chunk219_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_component2_pos : compactSamplesD6Chunk219.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_component2_neg : compactSamplesD6Chunk219.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_component2 : compactSamplesD6Chunk219.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk219_component2_pos compactSamplesD6Chunk219_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_component3_pos : compactSamplesD6Chunk219.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_component3_neg : compactSamplesD6Chunk219.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_component3 : compactSamplesD6Chunk219.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk219_component3_pos compactSamplesD6Chunk219_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk219_checked : compactSamplesD6Chunk219.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk219_component0 compactSamplesD6Chunk219_component1 compactSamplesD6Chunk219_component2 compactSamplesD6Chunk219_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk220 : List (CompactSampleData 6) := [
  ⟨⟨![11338, 11708, 13388, 14975, 15533, 15858], 23⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![9428, 9690, 11042, 11799, 12208, 14233], 19⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_component0_pos : compactSamplesD6Chunk220.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_component0_neg : compactSamplesD6Chunk220.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_component0 : compactSamplesD6Chunk220.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk220_component0_pos compactSamplesD6Chunk220_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_component1_pos : compactSamplesD6Chunk220.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_component1_neg : compactSamplesD6Chunk220.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_component1 : compactSamplesD6Chunk220.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk220_component1_pos compactSamplesD6Chunk220_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_component2_pos : compactSamplesD6Chunk220.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_component2_neg : compactSamplesD6Chunk220.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_component2 : compactSamplesD6Chunk220.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk220_component2_pos compactSamplesD6Chunk220_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_component3_pos : compactSamplesD6Chunk220.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_component3_neg : compactSamplesD6Chunk220.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_component3 : compactSamplesD6Chunk220.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk220_component3_pos compactSamplesD6Chunk220_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk220_checked : compactSamplesD6Chunk220.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk220_component0 compactSamplesD6Chunk220_component1 compactSamplesD6Chunk220_component2 compactSamplesD6Chunk220_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk221 : List (CompactSampleData 6) := [
  ⟨⟨![5089, 5168, 5708, 6016, 6146, 7873], 10⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4803333334, 4730666680⟩⟩⟩,
  ⟨⟨![8105, 9456, 10497, 10887, 11027, 11228], 17⟩, ⟨⟨4830000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_component0_pos : compactSamplesD6Chunk221.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_component0_neg : compactSamplesD6Chunk221.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_component0 : compactSamplesD6Chunk221.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk221_component0_pos compactSamplesD6Chunk221_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_component1_pos : compactSamplesD6Chunk221.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_component1_neg : compactSamplesD6Chunk221.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_component1 : compactSamplesD6Chunk221.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk221_component1_pos compactSamplesD6Chunk221_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_component2_pos : compactSamplesD6Chunk221.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_component2_neg : compactSamplesD6Chunk221.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_component2 : compactSamplesD6Chunk221.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk221_component2_pos compactSamplesD6Chunk221_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_component3_pos : compactSamplesD6Chunk221.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_component3_neg : compactSamplesD6Chunk221.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_component3 : compactSamplesD6Chunk221.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk221_component3_pos compactSamplesD6Chunk221_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk221_checked : compactSamplesD6Chunk221.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk221_component0 compactSamplesD6Chunk221_component1 compactSamplesD6Chunk221_component2 compactSamplesD6Chunk221_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk222 : List (CompactSampleData 6) := [
  ⟨⟨![9793, 10996, 11899, 12529, 13268, 13515], 20⟩, ⟨⟨4830000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![11783, 13046, 14051, 15192, 15638, 16690], 24⟩, ⟨⟨4830000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_component0_pos : compactSamplesD6Chunk222.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_component0_neg : compactSamplesD6Chunk222.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_component0 : compactSamplesD6Chunk222.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk222_component0_pos compactSamplesD6Chunk222_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_component1_pos : compactSamplesD6Chunk222.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_component1_neg : compactSamplesD6Chunk222.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_component1 : compactSamplesD6Chunk222.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk222_component1_pos compactSamplesD6Chunk222_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_component2_pos : compactSamplesD6Chunk222.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_component2_neg : compactSamplesD6Chunk222.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_component2 : compactSamplesD6Chunk222.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk222_component2_pos compactSamplesD6Chunk222_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_component3_pos : compactSamplesD6Chunk222.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_component3_neg : compactSamplesD6Chunk222.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_component3 : compactSamplesD6Chunk222.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk222_component3_pos compactSamplesD6Chunk222_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk222_checked : compactSamplesD6Chunk222.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk222_component0 compactSamplesD6Chunk222_component1 compactSamplesD6Chunk222_component2 compactSamplesD6Chunk222_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk223 : List (CompactSampleData 6) := [
  ⟨⟨![12488, 13286, 14668, 16256, 16572, 16730], 25⟩, ⟨⟨4830000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![8490, 8994, 10055, 10473, 10863, 12325], 17⟩, ⟨⟨4830000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_component0_pos : compactSamplesD6Chunk223.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_component0_neg : compactSamplesD6Chunk223.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_component0 : compactSamplesD6Chunk223.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk223_component0_pos compactSamplesD6Chunk223_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_component1_pos : compactSamplesD6Chunk223.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_component1_neg : compactSamplesD6Chunk223.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_component1 : compactSamplesD6Chunk223.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk223_component1_pos compactSamplesD6Chunk223_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_component2_pos : compactSamplesD6Chunk223.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_component2_neg : compactSamplesD6Chunk223.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_component2 : compactSamplesD6Chunk223.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk223_component2_pos compactSamplesD6Chunk223_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_component3_pos : compactSamplesD6Chunk223.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_component3_neg : compactSamplesD6Chunk223.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_component3 : compactSamplesD6Chunk223.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk223_component3_pos compactSamplesD6Chunk223_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk223_checked : compactSamplesD6Chunk223.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk223_component0 compactSamplesD6Chunk223_component1 compactSamplesD6Chunk223_component2 compactSamplesD6Chunk223_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk224 : List (CompactSampleData 6) := [
  ⟨⟨![5210, 5486, 5728, 5932, 6136, 7508], 10⟩, ⟨⟨4830000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4790000000⟩, ⟨4803333334, 4730666680⟩⟩⟩,
  ⟨⟨![10809, 12170, 13781, 14005, 14131, 14304], 22⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_component0_pos : compactSamplesD6Chunk224.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_component0_neg : compactSamplesD6Chunk224.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_component0 : compactSamplesD6Chunk224.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk224_component0_pos compactSamplesD6Chunk224_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_component1_pos : compactSamplesD6Chunk224.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_component1_neg : compactSamplesD6Chunk224.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_component1 : compactSamplesD6Chunk224.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk224_component1_pos compactSamplesD6Chunk224_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_component2_pos : compactSamplesD6Chunk224.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_component2_neg : compactSamplesD6Chunk224.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_component2 : compactSamplesD6Chunk224.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk224_component2_pos compactSamplesD6Chunk224_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_component3_pos : compactSamplesD6Chunk224.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_component3_neg : compactSamplesD6Chunk224.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_component3 : compactSamplesD6Chunk224.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk224_component3_pos compactSamplesD6Chunk224_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk224_checked : compactSamplesD6Chunk224.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk224_component0 compactSamplesD6Chunk224_component1 compactSamplesD6Chunk224_component2 compactSamplesD6Chunk224_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk225 : List (CompactSampleData 6) := [
  ⟨⟨![10191, 10894, 12142, 12384, 13099, 13290], 20⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![10307, 10796, 11989, 12498, 12976, 13434], 20⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_component0_pos : compactSamplesD6Chunk225.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_component0_neg : compactSamplesD6Chunk225.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_component0 : compactSamplesD6Chunk225.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk225_component0_pos compactSamplesD6Chunk225_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_component1_pos : compactSamplesD6Chunk225.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_component1_neg : compactSamplesD6Chunk225.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_component1 : compactSamplesD6Chunk225.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk225_component1_pos compactSamplesD6Chunk225_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_component2_pos : compactSamplesD6Chunk225.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_component2_neg : compactSamplesD6Chunk225.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_component2 : compactSamplesD6Chunk225.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk225_component2_pos compactSamplesD6Chunk225_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_component3_pos : compactSamplesD6Chunk225.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_component3_neg : compactSamplesD6Chunk225.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_component3 : compactSamplesD6Chunk225.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk225_component3_pos compactSamplesD6Chunk225_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk225_checked : compactSamplesD6Chunk225.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk225_component0 compactSamplesD6Chunk225_component1 compactSamplesD6Chunk225_component2 compactSamplesD6Chunk225_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk226 : List (CompactSampleData 6) := [
  ⟨⟨![14018, 14372, 15997, 17291, 17667, 17855], 27⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![11431, 11740, 13146, 13450, 14058, 15375], 22⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_component0_pos : compactSamplesD6Chunk226.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_component0_neg : compactSamplesD6Chunk226.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_component0 : compactSamplesD6Chunk226.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk226_component0_pos compactSamplesD6Chunk226_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_component1_pos : compactSamplesD6Chunk226.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_component1_neg : compactSamplesD6Chunk226.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_component1 : compactSamplesD6Chunk226.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk226_component1_pos compactSamplesD6Chunk226_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_component2_pos : compactSamplesD6Chunk226.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_component2_neg : compactSamplesD6Chunk226.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_component2 : compactSamplesD6Chunk226.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk226_component2_pos compactSamplesD6Chunk226_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_component3_pos : compactSamplesD6Chunk226.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_component3_neg : compactSamplesD6Chunk226.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_component3 : compactSamplesD6Chunk226.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk226_component3_pos compactSamplesD6Chunk226_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk226_checked : compactSamplesD6Chunk226.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk226_component0 compactSamplesD6Chunk226_component1 compactSamplesD6Chunk226_component2 compactSamplesD6Chunk226_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk227 : List (CompactSampleData 6) := [
  ⟨⟨![6982, 7156, 7494, 7647, 7953, 9568], 13⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4803333334, 4730666680⟩⟩⟩,
  ⟨⟨![3270, 3382, 3702, 3730, 3744, 3772], 6⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_component0_pos : compactSamplesD6Chunk227.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_component0_neg : compactSamplesD6Chunk227.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_component0 : compactSamplesD6Chunk227.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk227_component0_pos compactSamplesD6Chunk227_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_component1_pos : compactSamplesD6Chunk227.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_component1_neg : compactSamplesD6Chunk227.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_component1 : compactSamplesD6Chunk227.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk227_component1_pos compactSamplesD6Chunk227_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_component2_pos : compactSamplesD6Chunk227.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_component2_neg : compactSamplesD6Chunk227.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_component2 : compactSamplesD6Chunk227.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk227_component2_pos compactSamplesD6Chunk227_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_component3_pos : compactSamplesD6Chunk227.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_component3_neg : compactSamplesD6Chunk227.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_component3 : compactSamplesD6Chunk227.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk227_component3_pos compactSamplesD6Chunk227_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk227_checked : compactSamplesD6Chunk227.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk227_component0 compactSamplesD6Chunk227_component1 compactSamplesD6Chunk227_component2 compactSamplesD6Chunk227_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk228 : List (CompactSampleData 6) := [
  ⟨⟨![5464, 5632, 5908, 5964, 6488, 6544], 10⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![6582, 6750, 6989, 7270, 7664, 7945], 12⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_component0_pos : compactSamplesD6Chunk228.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_component0_neg : compactSamplesD6Chunk228.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_component0 : compactSamplesD6Chunk228.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk228_component0_pos compactSamplesD6Chunk228_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_component1_pos : compactSamplesD6Chunk228.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_component1_neg : compactSamplesD6Chunk228.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_component1 : compactSamplesD6Chunk228.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk228_component1_pos compactSamplesD6Chunk228_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_component2_pos : compactSamplesD6Chunk228.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_component2_neg : compactSamplesD6Chunk228.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_component2 : compactSamplesD6Chunk228.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk228_component2_pos compactSamplesD6Chunk228_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_component3_pos : compactSamplesD6Chunk228.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_component3_neg : compactSamplesD6Chunk228.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_component3 : compactSamplesD6Chunk228.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk228_component3_pos compactSamplesD6Chunk228_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk228_checked : compactSamplesD6Chunk228.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk228_component0 compactSamplesD6Chunk228_component1 compactSamplesD6Chunk228_component2 compactSamplesD6Chunk228_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk229 : List (CompactSampleData 6) := [
  ⟨⟨![8804, 8972, 9202, 9964, 10256, 10402], 16⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![7728, 7840, 8186, 8397, 8819, 9430], 14⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_component0_pos : compactSamplesD6Chunk229.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_component0_neg : compactSamplesD6Chunk229.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_component0 : compactSamplesD6Chunk229.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk229_component0_pos compactSamplesD6Chunk229_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_component1_pos : compactSamplesD6Chunk229.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_component1_neg : compactSamplesD6Chunk229.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_component1 : compactSamplesD6Chunk229.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk229_component1_pos compactSamplesD6Chunk229_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_component2_pos : compactSamplesD6Chunk229.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_component2_neg : compactSamplesD6Chunk229.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_component2 : compactSamplesD6Chunk229.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk229_component2_pos compactSamplesD6Chunk229_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_component3_pos : compactSamplesD6Chunk229.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_component3_neg : compactSamplesD6Chunk229.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_component3 : compactSamplesD6Chunk229.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk229_component3_pos compactSamplesD6Chunk229_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk229_checked : compactSamplesD6Chunk229.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk229_component0 compactSamplesD6Chunk229_component1 compactSamplesD6Chunk229_component2 compactSamplesD6Chunk229_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk230 : List (CompactSampleData 6) := [
  ⟨⟨![6624, 6736, 6894, 7047, 7353, 8546], 12⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4803333334, 4730666680⟩⟩⟩,
  ⟨⟨![3735, 3781, 4574, 4597, 4643, 7470], 8⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5053333334, 5097777760⟩, ⟨4839999996, 4800000000⟩, ⟨4807769844, 4694436526⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_component0_pos : compactSamplesD6Chunk230.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_component0_neg : compactSamplesD6Chunk230.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_component0 : compactSamplesD6Chunk230.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk230_component0_pos compactSamplesD6Chunk230_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_component1_pos : compactSamplesD6Chunk230.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_component1_neg : compactSamplesD6Chunk230.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_component1 : compactSamplesD6Chunk230.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk230_component1_pos compactSamplesD6Chunk230_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_component2_pos : compactSamplesD6Chunk230.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_component2_neg : compactSamplesD6Chunk230.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_component2 : compactSamplesD6Chunk230.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk230_component2_pos compactSamplesD6Chunk230_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_component3_pos : compactSamplesD6Chunk230.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_component3_neg : compactSamplesD6Chunk230.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_component3 : compactSamplesD6Chunk230.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk230_component3_pos compactSamplesD6Chunk230_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk230_checked : compactSamplesD6Chunk230.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk230_component0 compactSamplesD6Chunk230_component1 compactSamplesD6Chunk230_component2 compactSamplesD6Chunk230_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk231 : List (CompactSampleData 6) := [
  ⟨⟨![5584, 7424, 7488, 7520, 7584, 7600], 12⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2466666660, 2400000000⟩, ⟨2400000000, 2337777780⟩⟩⟩,
  ⟨⟨![7503, 9498, 9817, 9955, 10082, 10745], 16⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2466666660, 2400000000⟩, ⟨2400000000, 2337777780⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_component0_pos : compactSamplesD6Chunk231.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_component0_neg : compactSamplesD6Chunk231.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_component0 : compactSamplesD6Chunk231.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk231_component0_pos compactSamplesD6Chunk231_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_component1_pos : compactSamplesD6Chunk231.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_component1_neg : compactSamplesD6Chunk231.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_component1 : compactSamplesD6Chunk231.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk231_component1_pos compactSamplesD6Chunk231_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_component2_pos : compactSamplesD6Chunk231.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_component2_neg : compactSamplesD6Chunk231.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_component2 : compactSamplesD6Chunk231.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk231_component2_pos compactSamplesD6Chunk231_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_component3_pos : compactSamplesD6Chunk231.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_component3_neg : compactSamplesD6Chunk231.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_component3 : compactSamplesD6Chunk231.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk231_component3_pos compactSamplesD6Chunk231_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk231_checked : compactSamplesD6Chunk231.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk231_component0 compactSamplesD6Chunk231_component1 compactSamplesD6Chunk231_component2 compactSamplesD6Chunk231_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk232 : List (CompactSampleData 6) := [
  ⟨⟨![4703, 5790, 5999, 6105, 6274, 7129], 10⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2459999994, 2400000000⟩, ⟨2403333334, 2344000002⟩⟩⟩,
  ⟨⟨![5654, 6888, 7046, 7356, 7508, 8748], 12⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2453333328, 2400000000⟩, ⟨2406666668, 2350222224⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_component0_pos : compactSamplesD6Chunk232.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_component0_neg : compactSamplesD6Chunk232.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_component0 : compactSamplesD6Chunk232.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk232_component0_pos compactSamplesD6Chunk232_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_component1_pos : compactSamplesD6Chunk232.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_component1_neg : compactSamplesD6Chunk232.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_component1 : compactSamplesD6Chunk232.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk232_component1_pos compactSamplesD6Chunk232_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_component2_pos : compactSamplesD6Chunk232.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_component2_neg : compactSamplesD6Chunk232.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_component2 : compactSamplesD6Chunk232.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk232_component2_pos compactSamplesD6Chunk232_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_component3_pos : compactSamplesD6Chunk232.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_component3_neg : compactSamplesD6Chunk232.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_component3 : compactSamplesD6Chunk232.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk232_component3_pos compactSamplesD6Chunk232_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk232_checked : compactSamplesD6Chunk232.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk232_component0 compactSamplesD6Chunk232_component1 compactSamplesD6Chunk232_component2 compactSamplesD6Chunk232_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk233 : List (CompactSampleData 6) := [
  ⟨⟨![5694, 6874, 7086, 7216, 7428, 8902], 12⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩,
  ⟨⟨![5745, 6874, 6956, 7086, 7326, 9213], 12⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2439999996, 2400000000⟩, ⟨2413333336, 2362666668⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_component0_pos : compactSamplesD6Chunk233.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_component0_neg : compactSamplesD6Chunk233.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_component0 : compactSamplesD6Chunk233.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk233_component0_pos compactSamplesD6Chunk233_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_component1_pos : compactSamplesD6Chunk233.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_component1_neg : compactSamplesD6Chunk233.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_component1 : compactSamplesD6Chunk233.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk233_component1_pos compactSamplesD6Chunk233_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_component2_pos : compactSamplesD6Chunk233.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_component2_neg : compactSamplesD6Chunk233.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_component2 : compactSamplesD6Chunk233.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk233_component2_pos compactSamplesD6Chunk233_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_component3_pos : compactSamplesD6Chunk233.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_component3_neg : compactSamplesD6Chunk233.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_component3 : compactSamplesD6Chunk233.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk233_component3_pos compactSamplesD6Chunk233_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk233_checked : compactSamplesD6Chunk233.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk233_component0 compactSamplesD6Chunk233_component1 compactSamplesD6Chunk233_component2 compactSamplesD6Chunk233_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk234 : List (CompactSampleData 6) := [
  ⟨⟨![9909, 12318, 12841, 13085, 13519, 13928], 21⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2466666660, 2400000000⟩, ⟨2400000000, 2337777780⟩⟩⟩,
  ⟨⟨![10041, 12064, 12403, 12763, 13777, 14552], 21⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2459999994, 2400000000⟩, ⟨2403333334, 2344000002⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_component0_pos : compactSamplesD6Chunk234.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_component0_neg : compactSamplesD6Chunk234.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_component0 : compactSamplesD6Chunk234.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk234_component0_pos compactSamplesD6Chunk234_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_component1_pos : compactSamplesD6Chunk234.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_component1_neg : compactSamplesD6Chunk234.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_component1 : compactSamplesD6Chunk234.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk234_component1_pos compactSamplesD6Chunk234_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_component2_pos : compactSamplesD6Chunk234.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_component2_neg : compactSamplesD6Chunk234.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_component2 : compactSamplesD6Chunk234.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk234_component2_pos compactSamplesD6Chunk234_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_component3_pos : compactSamplesD6Chunk234.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_component3_neg : compactSamplesD6Chunk234.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_component3 : compactSamplesD6Chunk234.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk234_component3_pos compactSamplesD6Chunk234_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk234_checked : compactSamplesD6Chunk234.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk234_component0 compactSamplesD6Chunk234_component1 compactSamplesD6Chunk234_component2 compactSamplesD6Chunk234_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk235 : List (CompactSampleData 6) := [
  ⟨⟨![5728, 6854, 6961, 7294, 7678, 8685], 12⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2453333328, 2400000000⟩, ⟨2406666668, 2350222224⟩⟩⟩,
  ⟨⟨![4840, 5708, 5835, 5914, 6330, 7373], 10⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_component0_pos : compactSamplesD6Chunk235.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_component0_neg : compactSamplesD6Chunk235.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_component0 : compactSamplesD6Chunk235.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk235_component0_pos compactSamplesD6Chunk235_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_component1_pos : compactSamplesD6Chunk235.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_component1_neg : compactSamplesD6Chunk235.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_component1 : compactSamplesD6Chunk235.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk235_component1_pos compactSamplesD6Chunk235_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_component2_pos : compactSamplesD6Chunk235.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_component2_neg : compactSamplesD6Chunk235.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_component2 : compactSamplesD6Chunk235.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk235_component2_pos compactSamplesD6Chunk235_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_component3_pos : compactSamplesD6Chunk235.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_component3_neg : compactSamplesD6Chunk235.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_component3 : compactSamplesD6Chunk235.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk235_component3_pos compactSamplesD6Chunk235_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk235_checked : compactSamplesD6Chunk235.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk235_component0 compactSamplesD6Chunk235_component1 compactSamplesD6Chunk235_component2 compactSamplesD6Chunk235_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk236 : List (CompactSampleData 6) := [
  ⟨⟨![4891, 5708, 5756, 5835, 6279, 7531], 10⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2439999996, 2400000000⟩, ⟨2413333336, 2362666668⟩⟩⟩,
  ⟨⟨![12673, 14996, 15713, 16515, 16703, 17000], 26⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2466666660, 2400000000⟩, ⟨2400000000, 2337777780⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_component0_pos : compactSamplesD6Chunk236.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_component0_neg : compactSamplesD6Chunk236.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_component0 : compactSamplesD6Chunk236.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk236_component0_pos compactSamplesD6Chunk236_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_component1_pos : compactSamplesD6Chunk236.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_component1_neg : compactSamplesD6Chunk236.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_component1 : compactSamplesD6Chunk236.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk236_component1_pos compactSamplesD6Chunk236_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_component2_pos : compactSamplesD6Chunk236.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_component2_neg : compactSamplesD6Chunk236.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_component2 : compactSamplesD6Chunk236.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk236_component2_pos compactSamplesD6Chunk236_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_component3_pos : compactSamplesD6Chunk236.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_component3_neg : compactSamplesD6Chunk236.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_component3 : compactSamplesD6Chunk236.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk236_component3_pos compactSamplesD6Chunk236_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk236_checked : compactSamplesD6Chunk236.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk236_component0 compactSamplesD6Chunk236_component1 compactSamplesD6Chunk236_component2 compactSamplesD6Chunk236_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk237 : List (CompactSampleData 6) := [
  ⟨⟨![11487, 13188, 13471, 14407, 14952, 15295], 23⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2459999994, 2400000000⟩, ⟨2403333334, 2344000002⟩⟩⟩,
  ⟨⟨![10106, 11442, 11595, 12592, 12796, 13469], 20⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2453333328, 2400000000⟩, ⟨2406666668, 2350222224⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_component0_pos : compactSamplesD6Chunk237.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_component0_neg : compactSamplesD6Chunk237.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_component0 : compactSamplesD6Chunk237.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk237_component0_pos compactSamplesD6Chunk237_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_component1_pos : compactSamplesD6Chunk237.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_component1_neg : compactSamplesD6Chunk237.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_component1 : compactSamplesD6Chunk237.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk237_component1_pos compactSamplesD6Chunk237_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_component2_pos : compactSamplesD6Chunk237.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_component2_neg : compactSamplesD6Chunk237.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_component2 : compactSamplesD6Chunk237.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk237_component2_pos compactSamplesD6Chunk237_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_component3_pos : compactSamplesD6Chunk237.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_component3_neg : compactSamplesD6Chunk237.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_component3 : compactSamplesD6Chunk237.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk237_component3_pos compactSamplesD6Chunk237_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk237_checked : compactSamplesD6Chunk237.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk237_component0 compactSamplesD6Chunk237_component1 compactSamplesD6Chunk237_component2 compactSamplesD6Chunk237_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk238 : List (CompactSampleData 6) := [
  ⟨⟨![7310, 7998, 8072, 8945, 9019, 9056], 14⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩,
  ⟨⟨![3058, 3430, 3515, 3617, 3719, 4261], 6⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_component0_pos : compactSamplesD6Chunk238.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_component0_neg : compactSamplesD6Chunk238.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_component0 : compactSamplesD6Chunk238.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk238_component0_pos compactSamplesD6Chunk238_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_component1_pos : compactSamplesD6Chunk238.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_component1_neg : compactSamplesD6Chunk238.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_component1 : compactSamplesD6Chunk238.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk238_component1_pos compactSamplesD6Chunk238_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_component2_pos : compactSamplesD6Chunk238.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_component2_neg : compactSamplesD6Chunk238.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_component2 : compactSamplesD6Chunk238.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk238_component2_pos compactSamplesD6Chunk238_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_component3_pos : compactSamplesD6Chunk238.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_component3_neg : compactSamplesD6Chunk238.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_component3 : compactSamplesD6Chunk238.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk238_component3_pos compactSamplesD6Chunk238_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk238_checked : compactSamplesD6Chunk238.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk238_component0 compactSamplesD6Chunk238_component1 compactSamplesD6Chunk238_component2 compactSamplesD6Chunk238_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk239 : List (CompactSampleData 6) := [
  ⟨⟨![3109, 3430, 3464, 3566, 3668, 4363], 6⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2439999996, 2400000000⟩, ⟨2413333336, 2362666668⟩⟩⟩,
  ⟨⟨![12969, 14926, 15937, 16421, 16567, 16780], 26⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2466666660, 2400000000⟩, ⟨2400000000, 2337777780⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_component0_pos : compactSamplesD6Chunk239.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_component0_neg : compactSamplesD6Chunk239.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_component0 : compactSamplesD6Chunk239.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk239_component0_pos compactSamplesD6Chunk239_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_component1_pos : compactSamplesD6Chunk239.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_component1_neg : compactSamplesD6Chunk239.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_component1 : compactSamplesD6Chunk239.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk239_component1_pos compactSamplesD6Chunk239_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_component2_pos : compactSamplesD6Chunk239.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_component2_neg : compactSamplesD6Chunk239.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_component2 : compactSamplesD6Chunk239.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk239_component2_pos compactSamplesD6Chunk239_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_component3_pos : compactSamplesD6Chunk239.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_component3_neg : compactSamplesD6Chunk239.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_component3 : compactSamplesD6Chunk239.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk239_component3_pos compactSamplesD6Chunk239_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk239_checked : compactSamplesD6Chunk239.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk239_component0 compactSamplesD6Chunk239_component1 compactSamplesD6Chunk239_component2 compactSamplesD6Chunk239_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk240 : List (CompactSampleData 6) := [
  ⟨⟨![9853, 10896, 11262, 11764, 12197, 12428], 19⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2459999994, 2400000000⟩, ⟨2403333334, 2344000002⟩⟩⟩,
  ⟨⟨![8375, 9164, 9377, 9995, 10171, 10518], 16⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2453333328, 2400000000⟩, ⟨2406666668, 2350222224⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_component0_pos : compactSamplesD6Chunk240.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_component0_neg : compactSamplesD6Chunk240.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_component0 : compactSamplesD6Chunk240.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk240_component0_pos compactSamplesD6Chunk240_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_component1_pos : compactSamplesD6Chunk240.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_component1_neg : compactSamplesD6Chunk240.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_component1 : compactSamplesD6Chunk240.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk240_component1_pos compactSamplesD6Chunk240_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_component2_pos : compactSamplesD6Chunk240.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_component2_neg : compactSamplesD6Chunk240.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_component2 : compactSamplesD6Chunk240.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk240_component2_pos compactSamplesD6Chunk240_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_component3_pos : compactSamplesD6Chunk240.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_component3_neg : compactSamplesD6Chunk240.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_component3 : compactSamplesD6Chunk240.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk240_component3_pos compactSamplesD6Chunk240_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk240_checked : compactSamplesD6Chunk240.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk240_component0 compactSamplesD6Chunk240_component1 compactSamplesD6Chunk240_component2 compactSamplesD6Chunk240_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk241 : List (CompactSampleData 6) := [
  ⟨⟨![7384, 7998, 8109, 8908, 8982, 9019], 14⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩,
  ⟨⟨![3647, 3996, 4166, 4217, 4319, 4855], 7⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_component0_pos : compactSamplesD6Chunk241.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_component0_neg : compactSamplesD6Chunk241.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_component0 : compactSamplesD6Chunk241.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk241_component0_pos compactSamplesD6Chunk241_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_component1_pos : compactSamplesD6Chunk241.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_component1_neg : compactSamplesD6Chunk241.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_component1 : compactSamplesD6Chunk241.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk241_component1_pos compactSamplesD6Chunk241_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_component2_pos : compactSamplesD6Chunk241.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_component2_neg : compactSamplesD6Chunk241.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_component2 : compactSamplesD6Chunk241.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk241_component2_pos compactSamplesD6Chunk241_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_component3_pos : compactSamplesD6Chunk241.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_component3_neg : compactSamplesD6Chunk241.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_component3 : compactSamplesD6Chunk241.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk241_component3_pos compactSamplesD6Chunk241_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk241_checked : compactSamplesD6Chunk241.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk241_component0 compactSamplesD6Chunk241_component1 compactSamplesD6Chunk241_component2 compactSamplesD6Chunk241_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk242 : List (CompactSampleData 6) := [
  ⟨⟨![3160, 3430, 3498, 3549, 3651, 4312], 6⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2439999996, 2400000000⟩, ⟨2413333336, 2362666668⟩⟩⟩,
  ⟨⟨![11916, 12975, 13223, 13590, 13669, 13827], 22⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2466666660, 2400000000⟩, ⟨2400000000, 2337777780⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_component0_pos : compactSamplesD6Chunk242.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_component0_neg : compactSamplesD6Chunk242.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_component0 : compactSamplesD6Chunk242.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk242_component0_pos compactSamplesD6Chunk242_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_component1_pos : compactSamplesD6Chunk242.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_component1_neg : compactSamplesD6Chunk242.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_component1 : compactSamplesD6Chunk242.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk242_component1_pos compactSamplesD6Chunk242_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_component2_pos : compactSamplesD6Chunk242.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_component2_neg : compactSamplesD6Chunk242.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_component2 : compactSamplesD6Chunk242.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk242_component2_pos compactSamplesD6Chunk242_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_component3_pos : compactSamplesD6Chunk242.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_component3_neg : compactSamplesD6Chunk242.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_component3 : compactSamplesD6Chunk242.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk242_component3_pos compactSamplesD6Chunk242_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk242_checked : compactSamplesD6Chunk242.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk242_component0 compactSamplesD6Chunk242_component1 compactSamplesD6Chunk242_component2 compactSamplesD6Chunk242_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk243 : List (CompactSampleData 6) := [
  ⟨⟨![10248, 11015, 11205, 11600, 12073, 12259], 19⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2459999994, 2400000000⟩, ⟨2403333334, 2344000002⟩⟩⟩,
  ⟨⟨![9744, 10381, 10520, 11082, 11360, 11713], 18⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2453333328, 2400000000⟩, ⟨2406666668, 2350222224⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_component0_pos : compactSamplesD6Chunk243.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_component0_neg : compactSamplesD6Chunk243.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_component0 : compactSamplesD6Chunk243.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk243_component0_pos compactSamplesD6Chunk243_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_component1_pos : compactSamplesD6Chunk243.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_component1_neg : compactSamplesD6Chunk243.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_component1 : compactSamplesD6Chunk243.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk243_component1_pos compactSamplesD6Chunk243_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_component2_pos : compactSamplesD6Chunk243.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_component2_neg : compactSamplesD6Chunk243.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_component2 : compactSamplesD6Chunk243.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk243_component2_pos compactSamplesD6Chunk243_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_component3_pos : compactSamplesD6Chunk243.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_component3_neg : compactSamplesD6Chunk243.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_component3 : compactSamplesD6Chunk243.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk243_component3_pos compactSamplesD6Chunk243_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk243_checked : compactSamplesD6Chunk243.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk243_component0 compactSamplesD6Chunk243_component1 compactSamplesD6Chunk243_component2 compactSamplesD6Chunk243_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk244 : List (CompactSampleData 6) := [
  ⟨⟨![9240, 9747, 9835, 10646, 10822, 10910], 17⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩,
  ⟨⟨![5486, 5728, 5898, 6000, 6204, 6684], 10⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_component0_pos : compactSamplesD6Chunk244.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_component0_neg : compactSamplesD6Chunk244.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_component0 : compactSamplesD6Chunk244.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk244_component0_pos compactSamplesD6Chunk244_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_component1_pos : compactSamplesD6Chunk244.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_component1_neg : compactSamplesD6Chunk244.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_component1 : compactSamplesD6Chunk244.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk244_component1_pos compactSamplesD6Chunk244_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_component2_pos : compactSamplesD6Chunk244.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_component2_neg : compactSamplesD6Chunk244.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_component2 : compactSamplesD6Chunk244.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk244_component2_pos compactSamplesD6Chunk244_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_component3_pos : compactSamplesD6Chunk244.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_component3_neg : compactSamplesD6Chunk244.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_component3 : compactSamplesD6Chunk244.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk244_component3_pos compactSamplesD6Chunk244_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk244_checked : compactSamplesD6Chunk244.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk244_component0 compactSamplesD6Chunk244_component1 compactSamplesD6Chunk244_component2 compactSamplesD6Chunk244_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk245 : List (CompactSampleData 6) := [
  ⟨⟨![5486, 5728, 5796, 5898, 6102, 6990], 10⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2439999996, 2400000000⟩, ⟨2413333336, 2362666668⟩⟩⟩,
  ⟨⟨![6260, 6583, 6634, 6685, 6702, 6736], 11⟩, ⟨⟨320000000, 520000000⟩, ⟨186666680, 204444436⟩, ⟨0, 0⟩, ⟨33333340, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_component0_pos : compactSamplesD6Chunk245.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_component0_neg : compactSamplesD6Chunk245.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_component0 : compactSamplesD6Chunk245.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk245_component0_pos compactSamplesD6Chunk245_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_component1_pos : compactSamplesD6Chunk245.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_component1_neg : compactSamplesD6Chunk245.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_component1 : compactSamplesD6Chunk245.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk245_component1_pos compactSamplesD6Chunk245_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_component2_pos : compactSamplesD6Chunk245.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_component2_neg : compactSamplesD6Chunk245.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_component2 : compactSamplesD6Chunk245.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk245_component2_pos compactSamplesD6Chunk245_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_component3_pos : compactSamplesD6Chunk245.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_component3_neg : compactSamplesD6Chunk245.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_component3 : compactSamplesD6Chunk245.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk245_component3_pos compactSamplesD6Chunk245_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk245_checked : compactSamplesD6Chunk245.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk245_component0 compactSamplesD6Chunk245_component1 compactSamplesD6Chunk245_component2 compactSamplesD6Chunk245_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk246 : List (CompactSampleData 6) := [
  ⟨⟨![3996, 4115, 4166, 4217, 4336, 4370], 7⟩, ⟨⟨320000000, 520000000⟩, ⟨186666680, 204444436⟩, ⟨0, 0⟩, ⟨33333340, 0⟩⟩⟩,
  ⟨⟨![3996, 4081, 4132, 4234, 4336, 4421], 7⟩, ⟨⟨320000000, 520000000⟩, ⟨186666680, 204444436⟩, ⟨0, 0⟩, ⟨33333340, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_component0_pos : compactSamplesD6Chunk246.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_component0_neg : compactSamplesD6Chunk246.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_component0 : compactSamplesD6Chunk246.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk246_component0_pos compactSamplesD6Chunk246_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_component1_pos : compactSamplesD6Chunk246.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_component1_neg : compactSamplesD6Chunk246.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_component1 : compactSamplesD6Chunk246.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk246_component1_pos compactSamplesD6Chunk246_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_component2_pos : compactSamplesD6Chunk246.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_component2_neg : compactSamplesD6Chunk246.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_component2 : compactSamplesD6Chunk246.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk246_component2_pos compactSamplesD6Chunk246_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_component3_pos : compactSamplesD6Chunk246.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_component3_neg : compactSamplesD6Chunk246.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_component3 : compactSamplesD6Chunk246.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk246_component3_pos compactSamplesD6Chunk246_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk246_checked : compactSamplesD6Chunk246.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk246_component0 compactSamplesD6Chunk246_component1 compactSamplesD6Chunk246_component2 compactSamplesD6Chunk246_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk247 : List (CompactSampleData 6) := [
  ⟨⟨![3996, 4047, 4098, 4268, 4370, 4421], 7⟩, ⟨⟨320000000, 520000000⟩, ⟨186666680, 204444436⟩, ⟨0, 0⟩, ⟨33333340, 0⟩⟩⟩,
  ⟨⟨![3430, 3464, 3549, 3600, 3702, 3855], 6⟩, ⟨⟨320000000, 520000000⟩, ⟨186666680, 204444436⟩, ⟨0, 0⟩, ⟨33333340, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_component0_pos : compactSamplesD6Chunk247.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_component0_neg : compactSamplesD6Chunk247.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_component0 : compactSamplesD6Chunk247.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk247_component0_pos compactSamplesD6Chunk247_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_component1_pos : compactSamplesD6Chunk247.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_component1_neg : compactSamplesD6Chunk247.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_component1 : compactSamplesD6Chunk247.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk247_component1_pos compactSamplesD6Chunk247_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_component2_pos : compactSamplesD6Chunk247.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_component2_neg : compactSamplesD6Chunk247.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_component2 : compactSamplesD6Chunk247.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk247_component2_pos compactSamplesD6Chunk247_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_component3_pos : compactSamplesD6Chunk247.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_component3_neg : compactSamplesD6Chunk247.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_component3 : compactSamplesD6Chunk247.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk247_component3_pos compactSamplesD6Chunk247_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk247_checked : compactSamplesD6Chunk247.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk247_component0 compactSamplesD6Chunk247_component1 compactSamplesD6Chunk247_component2 compactSamplesD6Chunk247_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk248 : List (CompactSampleData 6) := [
  ⟨⟨![3430, 3464, 3498, 3549, 3651, 4008], 6⟩, ⟨⟨320000000, 520000000⟩, ⟨186666680, 204444436⟩, ⟨0, 0⟩, ⟨33333340, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_component0_pos : compactSamplesD6Chunk248.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_component0_neg : compactSamplesD6Chunk248.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_component0 : compactSamplesD6Chunk248.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk248_component0_pos compactSamplesD6Chunk248_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_component1_pos : compactSamplesD6Chunk248.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_component1_neg : compactSamplesD6Chunk248.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_component1 : compactSamplesD6Chunk248.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk248_component1_pos compactSamplesD6Chunk248_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_component2_pos : compactSamplesD6Chunk248.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_component2_neg : compactSamplesD6Chunk248.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_component2 : compactSamplesD6Chunk248.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk248_component2_pos compactSamplesD6Chunk248_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_component3_pos : compactSamplesD6Chunk248.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_component3_neg : compactSamplesD6Chunk248.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_component3 : compactSamplesD6Chunk248.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk248_component3_pos compactSamplesD6Chunk248_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk248_checked : compactSamplesD6Chunk248.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk248_component0 compactSamplesD6Chunk248_component1 compactSamplesD6Chunk248_component2 compactSamplesD6Chunk248_component3

end Goldbach.DS6.Finite

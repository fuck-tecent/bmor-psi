import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersChunks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock18
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SampleChecks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersLedger
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock3
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock19
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock20

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD6DataBlock25 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_rows01 : sliceAll (List.finRange geometryD6Chunk175Packet.masses.length) (geometryD6Chunk175Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_rows02 : sliceAll (List.finRange geometryD6Chunk175Packet.masses.length) (geometryD6Chunk175Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_rows03 : sliceAll (List.finRange geometryD6Chunk175Packet.masses.length) (geometryD6Chunk175Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_rows04 : sliceAll (List.finRange geometryD6Chunk175Packet.masses.length) (geometryD6Chunk175Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_rows05 : sliceAll (List.finRange geometryD6Chunk175Packet.masses.length) (geometryD6Chunk175Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_rows06 : sliceAll (List.finRange geometryD6Chunk175Packet.masses.length) (geometryD6Chunk175Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_rows07 : sliceAll (List.finRange geometryD6Chunk175Packet.masses.length) (geometryD6Chunk175Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_rows08 : sliceAll (List.finRange geometryD6Chunk175Packet.masses.length) (geometryD6Chunk175Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_rows09 : sliceAll (List.finRange geometryD6Chunk175Packet.masses.length) (geometryD6Chunk175Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_rows10 : sliceAll (List.finRange geometryD6Chunk175Packet.masses.length) (geometryD6Chunk175Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_rows11 : sliceAll (List.finRange geometryD6Chunk175Packet.masses.length) (geometryD6Chunk175Packet.massTest compactGrid [2, 3, 4, 5]) 40 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_rows_all : sliceLedger (List.finRange geometryD6Chunk175Packet.masses.length) (geometryD6Chunk175Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk175_rows01, geometryD6Chunk175_rows02, geometryD6Chunk175_rows03, geometryD6Chunk175_rows04, geometryD6Chunk175_rows05, geometryD6Chunk175_rows06, geometryD6Chunk175_rows07, geometryD6Chunk175_rows08, geometryD6Chunk175_rows09, geometryD6Chunk175_rows10, geometryD6Chunk175_rows11] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_misc : geometryD6Chunk176Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_vertices01 : sliceAll geometryD6Chunk176Packet.geometry.vertices (geometryD6Chunk176Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_vertices02 : sliceAll geometryD6Chunk176Packet.geometry.vertices (geometryD6Chunk176Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_vertices03 : sliceAll geometryD6Chunk176Packet.geometry.vertices (geometryD6Chunk176Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_vertices04 : sliceAll geometryD6Chunk176Packet.geometry.vertices (geometryD6Chunk176Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_vertices_all : sliceLedger geometryD6Chunk176Packet.geometry.vertices (geometryD6Chunk176Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk176_vertices01, geometryD6Chunk176_vertices02, geometryD6Chunk176_vertices03, geometryD6Chunk176_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes01 : sliceAll geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes02 : sliceAll geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes03 : sliceAll geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes04 : sliceAll geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes05 : sliceAll geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes06 : sliceAll geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes07 : sliceAll geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes08 : sliceAll geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes09 : sliceAll geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes10 : sliceAll geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes11 : sliceAll geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes12 : sliceAll geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 44 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_planes_all : sliceLedger geometryD6Chunk176Packet.geometry.planes (fun G => G.check geometryD6Chunk176Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk176_planes01, geometryD6Chunk176_planes02, geometryD6Chunk176_planes03, geometryD6Chunk176_planes04, geometryD6Chunk176_planes05, geometryD6Chunk176_planes06, geometryD6Chunk176_planes07, geometryD6Chunk176_planes08, geometryD6Chunk176_planes09, geometryD6Chunk176_planes10, geometryD6Chunk176_planes11, geometryD6Chunk176_planes12] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_pairs01 : sliceAll (List.range geometryD6Chunk176Packet.geometry.faces.length) geometryD6Chunk176Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_pairs02 : sliceAll (List.range geometryD6Chunk176Packet.geometry.faces.length) geometryD6Chunk176Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_pairs03 : sliceAll (List.range geometryD6Chunk176Packet.geometry.faces.length) geometryD6Chunk176Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_pairs04 : sliceAll (List.range geometryD6Chunk176Packet.geometry.faces.length) geometryD6Chunk176Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_pairs05 : sliceAll (List.range geometryD6Chunk176Packet.geometry.faces.length) geometryD6Chunk176Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_pairs06 : sliceAll (List.range geometryD6Chunk176Packet.geometry.faces.length) geometryD6Chunk176Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_pairs07 : sliceAll (List.range geometryD6Chunk176Packet.geometry.faces.length) geometryD6Chunk176Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_pairs08 : sliceAll (List.range geometryD6Chunk176Packet.geometry.faces.length) geometryD6Chunk176Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_pairs09 : sliceAll (List.range geometryD6Chunk176Packet.geometry.faces.length) geometryD6Chunk176Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_pairs10 : sliceAll (List.range geometryD6Chunk176Packet.geometry.faces.length) geometryD6Chunk176Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_pairs_all : sliceLedger (List.range geometryD6Chunk176Packet.geometry.faces.length) geometryD6Chunk176Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk176_pairs01, geometryD6Chunk176_pairs02, geometryD6Chunk176_pairs03, geometryD6Chunk176_pairs04, geometryD6Chunk176_pairs05, geometryD6Chunk176_pairs06, geometryD6Chunk176_pairs07, geometryD6Chunk176_pairs08, geometryD6Chunk176_pairs09, geometryD6Chunk176_pairs10] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows01 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows02 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows03 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows04 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows05 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows06 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows07 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows08 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows09 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows10 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows11 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows12 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows13 : sliceAll (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_rows_all : sliceLedger (List.finRange geometryD6Chunk176Packet.masses.length) (geometryD6Chunk176Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk176_rows01, geometryD6Chunk176_rows02, geometryD6Chunk176_rows03, geometryD6Chunk176_rows04, geometryD6Chunk176_rows05, geometryD6Chunk176_rows06, geometryD6Chunk176_rows07, geometryD6Chunk176_rows08, geometryD6Chunk176_rows09, geometryD6Chunk176_rows10, geometryD6Chunk176_rows11, geometryD6Chunk176_rows12, geometryD6Chunk176_rows13] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk177 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 411530345525496400000000⟩, ⟨0, 411530105732996180000000⟩)
  | .score2 => (⟨0, 287417931565320818386480⟩, ⟨0, 287417764091244684092876⟩)
  | .score3 => (⟨229602912622722522665602, 0⟩, ⟨229603047604089804153734, 0⟩)
  | .score4 => (⟨310719191191901704863518, 0⟩, ⟨310719371446608322153124, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨287417764091244684092876, 0⟩, ⟨287417931565320818386480, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨58790015104713740000000, 0⟩, ⟨58790049360785200000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk177_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk154 compactSamplesD6Chunk154_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk155 compactSamplesD6Chunk155_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk177_ledger : (compactLinkedCheck geometryD6Chunk177 priceD6Chunk177_scores priceD6Chunk177 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk177) 146932807680000000000000 866726574480) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk177_checked : compactChargeCheck geometryD6Chunk177 priceD6Chunk177 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk177_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk177_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk177) 146932807680000000000000 866726574480 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk177_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk178 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 160390582732628360000000⟩, ⟨0, 160390557769612800000000⟩)
  | .score2 => (⟨0, 112018785571457765440952⟩, ⟨0, 112018768136976017256960⟩)
  | .score3 => (⟨80195278884806400000000, 0⟩, ⟨80195291366314180000000, 0⟩)
  | .score4 => (⟨127294055534306813218560, 0⟩, ⟨127294075346218020378372, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨112018768136976017256960, 0⟩, ⟨112018785571457765440952, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨22912936824230400000000, 0⟩, ⟨22912940390375480000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk178_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk155 compactSamplesD6Chunk155_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk178_ledger : (compactLinkedCheck geometryD6Chunk178 priceD6Chunk178_scores priceD6Chunk178 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk178) 146932807680000000000000 339025317570) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk178_checked : compactChargeCheck geometryD6Chunk178 priceD6Chunk178 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk178_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk178_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk178) 146932807680000000000000 339025317570 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk178_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk179 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1026163344559782240000000⟩, ⟨0, 1026163025707549940000000⟩)
  | .score2 => (⟨0, 716685292222882562839968⟩, ⟨0, 716685069532502426648108⟩)
  | .score3 => (⟨610811315052941386118572, 0⟩, ⟨610811504845933766097312, 0⟩)
  | .score4 => (⟨749261655606086102865490, 0⟩, ⟨749261888418753760685040, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨716685069532502426648108, 0⟩, ⟨716685292222882562839968, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨146594717958221420000000, 0⟩, ⟨146594763508540320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk179_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk156 compactSamplesD6Chunk156_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk179_ledger : (compactLinkedCheck geometryD6Chunk179 priceD6Chunk179_scores priceD6Chunk179 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk179) 146932807680000000000000 2160054826200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk179_checked : compactChargeCheck geometryD6Chunk179 priceD6Chunk179 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk179_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk179_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk179) 146932807680000000000000 2160054826200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk179_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk180 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2467623448159589160000000⟩, ⟨0, 2467622277434548780000000⟩)
  | .score2 => (⟨0, 1723419026235995519071512⟩, ⟨0, 1723418208587009979318196⟩)
  | .score3 => (⟨1586328571670463109506446, 0⟩, ⟨1586329324279400914863012, 0⟩)
  | .score4 => (⟨1723418173335263158824642, 0⟩, ⟨1723418990984231973934524, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1723418208587009979318196, 0⟩, ⟨1723419026235995519071512, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨35251746820493554, 0⟩, ⟨35251763545136988, 0⟩)
  | .rough => (⟨352517468204935540000000, 0⟩, ⟨352517635451369880000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk180_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk156 compactSamplesD6Chunk156_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk180_ledger : (compactLinkedCheck geometryD6Chunk180 priceD6Chunk180_scores priceD6Chunk180 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk180) 146932807680000000000000 5132786112900) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk180_checked : compactChargeCheck geometryD6Chunk180 priceD6Chunk180 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk180_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk180_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk180) 146932807680000000000000 5132786112900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk180_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk181 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 551604804558665120000000⟩, ⟨0, 551604363976911360000000⟩)
  | .score2 => (⟨0, 321769368198340484244728⟩, ⟨0, 321769111192398230899584⟩)
  | .score3 => (⟨114917571231820166859072, 0⟩, ⟨114917663019681862011124, 0⟩)
  | .score4 => (⟨337091446208912430141216, 0⟩, ⟨337091715453230001265122, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨321769111192398230899584, 0⟩, ⟨321769368198340484244728, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨68950545497113920000000, 0⟩, ⟨68950600569833140000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk181_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk157 compactSamplesD6Chunk157_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk181_ledger : (compactLinkedCheck geometryD6Chunk181 priceD6Chunk181_scores priceD6Chunk181 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk181) 146932807680000000000000 1003743367560) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk181_checked : compactChargeCheck geometryD6Chunk181 priceD6Chunk181 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk181_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk181_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk181) 146932807680000000000000 1003743367560 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk181_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_misc : geometryD6Chunk182Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_vertices01 : sliceAll geometryD6Chunk182Packet.geometry.vertices (geometryD6Chunk182Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_vertices02 : sliceAll geometryD6Chunk182Packet.geometry.vertices (geometryD6Chunk182Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_vertices03 : sliceAll geometryD6Chunk182Packet.geometry.vertices (geometryD6Chunk182Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_vertices04 : sliceAll geometryD6Chunk182Packet.geometry.vertices (geometryD6Chunk182Packet.vertexTest compactGrid) 21 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_vertices_all : sliceLedger geometryD6Chunk182Packet.geometry.vertices (geometryD6Chunk182Packet.vertexTest compactGrid) 0 [7, 7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk182_vertices01, geometryD6Chunk182_vertices02, geometryD6Chunk182_vertices03, geometryD6Chunk182_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes01 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes02 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes03 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes04 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes05 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes06 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes07 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes08 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes09 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes10 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes11 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes12 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes13 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes14 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes15 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes16 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes17 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 64 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes18 : sliceAll geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 68 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_planes_all : sliceLedger geometryD6Chunk182Packet.geometry.planes (fun G => G.check geometryD6Chunk182Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk182_planes01, geometryD6Chunk182_planes02, geometryD6Chunk182_planes03, geometryD6Chunk182_planes04, geometryD6Chunk182_planes05, geometryD6Chunk182_planes06, geometryD6Chunk182_planes07, geometryD6Chunk182_planes08, geometryD6Chunk182_planes09, geometryD6Chunk182_planes10, geometryD6Chunk182_planes11, geometryD6Chunk182_planes12, geometryD6Chunk182_planes13, geometryD6Chunk182_planes14, geometryD6Chunk182_planes15, geometryD6Chunk182_planes16, geometryD6Chunk182_planes17, geometryD6Chunk182_planes18] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs01 : sliceAll (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs02 : sliceAll (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs03 : sliceAll (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs04 : sliceAll (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs05 : sliceAll (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs06 : sliceAll (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs07 : sliceAll (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs08 : sliceAll (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs09 : sliceAll (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs10 : sliceAll (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs11 : sliceAll (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 50 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs12 : sliceAll (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 55 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_pairs_all : sliceLedger (List.range geometryD6Chunk182Packet.geometry.faces.length) geometryD6Chunk182Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk182_pairs01, geometryD6Chunk182_pairs02, geometryD6Chunk182_pairs03, geometryD6Chunk182_pairs04, geometryD6Chunk182_pairs05, geometryD6Chunk182_pairs06, geometryD6Chunk182_pairs07, geometryD6Chunk182_pairs08, geometryD6Chunk182_pairs09, geometryD6Chunk182_pairs10, geometryD6Chunk182_pairs11, geometryD6Chunk182_pairs12] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows01 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows02 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows03 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows04 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows05 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows06 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows07 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows08 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows09 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows10 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows11 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows12 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows13 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows14 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows15 : sliceAll (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 56 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_rows_all : sliceLedger (List.finRange geometryD6Chunk182Packet.masses.length) (geometryD6Chunk182Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk182_rows01, geometryD6Chunk182_rows02, geometryD6Chunk182_rows03, geometryD6Chunk182_rows04, geometryD6Chunk182_rows05, geometryD6Chunk182_rows06, geometryD6Chunk182_rows07, geometryD6Chunk182_rows08, geometryD6Chunk182_rows09, geometryD6Chunk182_rows10, geometryD6Chunk182_rows11, geometryD6Chunk182_rows12, geometryD6Chunk182_rows13, geometryD6Chunk182_rows14, geometryD6Chunk182_rows15] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk183 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 6917394687846816000000000⟩, ⟨0, 6917392402045558720000000⟩)
  | .score2 => (⟨0, 4035145633054949894750400⟩, ⟨0, 4035144299671302211647568⟩)
  | .score3 => (⟨864674050255694840000000, 0⟩, ⟨864674335980852000000000, 0⟩)
  | .score4 => (⟨4611593522396090395698428, 0⟩, ⟨4611595046263128564608400, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4035144299671302211647568, 0⟩, ⟨4035145633054949894750400, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨864674050255694840000000, 0⟩, ⟨864674335980852000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk183_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk158 compactSamplesD6Chunk158_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk183_ledger : (compactLinkedCheck geometryD6Chunk183 priceD6Chunk183_scores priceD6Chunk183 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk183) 146932807680000000000000 12362700883860) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk183_checked : compactChargeCheck geometryD6Chunk183 priceD6Chunk183 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk183_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk183_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk183) 146932807680000000000000 12362700883860 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk183_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_misc : geometryD6Chunk184Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_vertices01 : sliceAll geometryD6Chunk184Packet.geometry.vertices (geometryD6Chunk184Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_vertices02 : sliceAll geometryD6Chunk184Packet.geometry.vertices (geometryD6Chunk184Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_vertices03 : sliceAll geometryD6Chunk184Packet.geometry.vertices (geometryD6Chunk184Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_vertices04 : sliceAll geometryD6Chunk184Packet.geometry.vertices (geometryD6Chunk184Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_vertices_all : sliceLedger geometryD6Chunk184Packet.geometry.vertices (geometryD6Chunk184Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk184_vertices01, geometryD6Chunk184_vertices02, geometryD6Chunk184_vertices03, geometryD6Chunk184_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes01 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes02 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes03 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes04 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes05 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes06 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes07 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes08 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes09 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes10 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes11 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes12 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes13 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes14 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes15 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes16 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes17 : sliceAll geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 64 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_planes_all : sliceLedger geometryD6Chunk184Packet.geometry.planes (fun G => G.check geometryD6Chunk184Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk184_planes01, geometryD6Chunk184_planes02, geometryD6Chunk184_planes03, geometryD6Chunk184_planes04, geometryD6Chunk184_planes05, geometryD6Chunk184_planes06, geometryD6Chunk184_planes07, geometryD6Chunk184_planes08, geometryD6Chunk184_planes09, geometryD6Chunk184_planes10, geometryD6Chunk184_planes11, geometryD6Chunk184_planes12, geometryD6Chunk184_planes13, geometryD6Chunk184_planes14, geometryD6Chunk184_planes15, geometryD6Chunk184_planes16, geometryD6Chunk184_planes17] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_pairs01 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_pairs02 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_pairs03 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_pairs04 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_pairs05 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_pairs06 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_pairs07 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_pairs08 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_pairs09 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_pairs10 : sliceAll (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 45 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_pairs_all : sliceLedger (List.range geometryD6Chunk184Packet.geometry.faces.length) geometryD6Chunk184Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk184_pairs01, geometryD6Chunk184_pairs02, geometryD6Chunk184_pairs03, geometryD6Chunk184_pairs04, geometryD6Chunk184_pairs05, geometryD6Chunk184_pairs06, geometryD6Chunk184_pairs07, geometryD6Chunk184_pairs08, geometryD6Chunk184_pairs09, geometryD6Chunk184_pairs10] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows01 : sliceAll (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows02 : sliceAll (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows03 : sliceAll (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows04 : sliceAll (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows05 : sliceAll (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows06 : sliceAll (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows07 : sliceAll (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows08 : sliceAll (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows09 : sliceAll (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows10 : sliceAll (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows11 : sliceAll (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows12 : sliceAll (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_rows_all : sliceLedger (List.finRange geometryD6Chunk184Packet.masses.length) (geometryD6Chunk184Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk184_rows01, geometryD6Chunk184_rows02, geometryD6Chunk184_rows03, geometryD6Chunk184_rows04, geometryD6Chunk184_rows05, geometryD6Chunk184_rows06, geometryD6Chunk184_rows07, geometryD6Chunk184_rows08, geometryD6Chunk184_rows09, geometryD6Chunk184_rows10, geometryD6Chunk184_rows11, geometryD6Chunk184_rows12] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_misc : geometryD6Chunk185Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_vertices01 : sliceAll geometryD6Chunk185Packet.geometry.vertices (geometryD6Chunk185Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_vertices02 : sliceAll geometryD6Chunk185Packet.geometry.vertices (geometryD6Chunk185Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_vertices03 : sliceAll geometryD6Chunk185Packet.geometry.vertices (geometryD6Chunk185Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_vertices04 : sliceAll geometryD6Chunk185Packet.geometry.vertices (geometryD6Chunk185Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_vertices_all : sliceLedger geometryD6Chunk185Packet.geometry.vertices (geometryD6Chunk185Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk185_vertices01, geometryD6Chunk185_vertices02, geometryD6Chunk185_vertices03, geometryD6Chunk185_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_planes01 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_planes02 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_planes03 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_planes04 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_planes05 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_planes06 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_planes07 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_planes08 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_planes09 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_planes10 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_planes11 : sliceAll geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_planes_all : sliceLedger geometryD6Chunk185Packet.geometry.planes (fun G => G.check geometryD6Chunk185Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk185_planes01, geometryD6Chunk185_planes02, geometryD6Chunk185_planes03, geometryD6Chunk185_planes04, geometryD6Chunk185_planes05, geometryD6Chunk185_planes06, geometryD6Chunk185_planes07, geometryD6Chunk185_planes08, geometryD6Chunk185_planes09, geometryD6Chunk185_planes10, geometryD6Chunk185_planes11] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_pairs01 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_pairs02 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_pairs03 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_pairs04 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_pairs05 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_pairs06 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_pairs07 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_pairs08 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_pairs09 : sliceAll (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_pairs_all : sliceLedger (List.range geometryD6Chunk185Packet.geometry.faces.length) geometryD6Chunk185Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk185_pairs01, geometryD6Chunk185_pairs02, geometryD6Chunk185_pairs03, geometryD6Chunk185_pairs04, geometryD6Chunk185_pairs05, geometryD6Chunk185_pairs06, geometryD6Chunk185_pairs07, geometryD6Chunk185_pairs08, geometryD6Chunk185_pairs09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows01 : sliceAll (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows02 : sliceAll (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows03 : sliceAll (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows04 : sliceAll (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows05 : sliceAll (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows06 : sliceAll (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows07 : sliceAll (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows08 : sliceAll (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows09 : sliceAll (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows10 : sliceAll (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows11 : sliceAll (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows12 : sliceAll (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 44 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_rows_all : sliceLedger (List.finRange geometryD6Chunk185Packet.masses.length) (geometryD6Chunk185Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk185_rows01, geometryD6Chunk185_rows02, geometryD6Chunk185_rows03, geometryD6Chunk185_rows04, geometryD6Chunk185_rows05, geometryD6Chunk185_rows06, geometryD6Chunk185_rows07, geometryD6Chunk185_rows08, geometryD6Chunk185_rows09, geometryD6Chunk185_rows10, geometryD6Chunk185_rows11, geometryD6Chunk185_rows12] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk186 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 626512252549691360000000⟩, ⟨0, 626511625069804320000000⟩)
  | .score2 => (⟨0, 382868482179475495474108⟩, ⟨0, 382868098719661307564196⟩)
  | .score3 => (⟨247994179702534001084964, 0⟩, ⟨247994428079984058752572, 0⟩)
  | .score4 => (⟨400271189844339377886630, 0⟩, ⟨400271590734140841520490, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨382868098719661307564196, 0⟩, ⟨382868482179475495474108, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨78313953133725540000000, 0⟩, ⟨78314031568711420000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk186_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk159 compactSamplesD6Chunk159_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk186_ledger : (compactLinkedCheck geometryD6Chunk186 priceD6Chunk186_scores priceD6Chunk186 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk186) 146932807680000000000000 1156311458640) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk186_checked : compactChargeCheck geometryD6Chunk186 priceD6Chunk186 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk186_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk186_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk186) 146932807680000000000000 1156311458640 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk186_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_misc : geometryD6Chunk187Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_vertices01 : sliceAll geometryD6Chunk187Packet.geometry.vertices (geometryD6Chunk187Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_vertices02 : sliceAll geometryD6Chunk187Packet.geometry.vertices (geometryD6Chunk187Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_vertices03 : sliceAll geometryD6Chunk187Packet.geometry.vertices (geometryD6Chunk187Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_vertices04 : sliceAll geometryD6Chunk187Packet.geometry.vertices (geometryD6Chunk187Packet.vertexTest compactGrid) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_vertices_all : sliceLedger geometryD6Chunk187Packet.geometry.vertices (geometryD6Chunk187Packet.vertexTest compactGrid) 0 [7, 7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk187_vertices01, geometryD6Chunk187_vertices02, geometryD6Chunk187_vertices03, geometryD6Chunk187_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes01 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes02 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes03 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes04 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes05 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes06 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes07 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes08 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes09 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes10 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes11 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes12 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes13 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes14 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes15 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes16 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes17 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 64 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes18 : sliceAll geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 68 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_planes_all : sliceLedger geometryD6Chunk187Packet.geometry.planes (fun G => G.check geometryD6Chunk187Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk187_planes01, geometryD6Chunk187_planes02, geometryD6Chunk187_planes03, geometryD6Chunk187_planes04, geometryD6Chunk187_planes05, geometryD6Chunk187_planes06, geometryD6Chunk187_planes07, geometryD6Chunk187_planes08, geometryD6Chunk187_planes09, geometryD6Chunk187_planes10, geometryD6Chunk187_planes11, geometryD6Chunk187_planes12, geometryD6Chunk187_planes13, geometryD6Chunk187_planes14, geometryD6Chunk187_planes15, geometryD6Chunk187_planes16, geometryD6Chunk187_planes17, geometryD6Chunk187_planes18] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs01 : sliceAll (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs02 : sliceAll (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs03 : sliceAll (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs04 : sliceAll (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs05 : sliceAll (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs06 : sliceAll (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs07 : sliceAll (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs08 : sliceAll (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs09 : sliceAll (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs10 : sliceAll (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs11 : sliceAll (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 50 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs12 : sliceAll (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 55 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_pairs_all : sliceLedger (List.range geometryD6Chunk187Packet.geometry.faces.length) geometryD6Chunk187Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk187_pairs01, geometryD6Chunk187_pairs02, geometryD6Chunk187_pairs03, geometryD6Chunk187_pairs04, geometryD6Chunk187_pairs05, geometryD6Chunk187_pairs06, geometryD6Chunk187_pairs07, geometryD6Chunk187_pairs08, geometryD6Chunk187_pairs09, geometryD6Chunk187_pairs10, geometryD6Chunk187_pairs11, geometryD6Chunk187_pairs12] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows01 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows02 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows03 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows04 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows05 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows06 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows07 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows08 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows09 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows10 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows11 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows12 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows13 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows14 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows15 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 56 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_rows_all : sliceLedger (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk187_rows01, geometryD6Chunk187_rows02, geometryD6Chunk187_rows03, geometryD6Chunk187_rows04, geometryD6Chunk187_rows05, geometryD6Chunk187_rows06, geometryD6Chunk187_rows07, geometryD6Chunk187_rows08, geometryD6Chunk187_rows09, geometryD6Chunk187_rows10, geometryD6Chunk187_rows11, geometryD6Chunk187_rows12, geometryD6Chunk187_rows13, geometryD6Chunk187_rows14, geometryD6Chunk187_rows15] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk188 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 408182679814222560000000⟩, ⟨0, 408182518636733920000000⟩)
  | .score2 => (⟨0, 249444895030248376797468⟩, ⟨0, 249444796532924204830076⟩)
  | .score3 => (⟨127557037073979350000000, 0⟩, ⟨127557087441944550000000, 0⟩)
  | .score4 => (⟨283459997915516226564786, 0⟩, ⟨283460109844294427334498, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨249444796532924204830076, 0⟩, ⟨249444895030248376797468, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨51022814829591740000000, 0⟩, ⟨51022834976777820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk188_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk160 compactSamplesD6Chunk160_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk188_ledger : (compactLinkedCheck geometryD6Chunk188 priceD6Chunk188_scores priceD6Chunk188 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk188) 146932807680000000000000 758332391940) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk188_checked : compactChargeCheck geometryD6Chunk188 priceD6Chunk188 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk188_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk188_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk188) 146932807680000000000000 758332391940 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk188_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_misc : geometryD6Chunk189Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_vertices01 : sliceAll geometryD6Chunk189Packet.geometry.vertices (geometryD6Chunk189Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_vertices02 : sliceAll geometryD6Chunk189Packet.geometry.vertices (geometryD6Chunk189Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_vertices03 : sliceAll geometryD6Chunk189Packet.geometry.vertices (geometryD6Chunk189Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_vertices_all : sliceLedger geometryD6Chunk189Packet.geometry.vertices (geometryD6Chunk189Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk189_vertices01, geometryD6Chunk189_vertices02, geometryD6Chunk189_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes01 : sliceAll geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes02 : sliceAll geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes03 : sliceAll geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes04 : sliceAll geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes05 : sliceAll geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes06 : sliceAll geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes07 : sliceAll geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes08 : sliceAll geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes09 : sliceAll geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes10 : sliceAll geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes11 : sliceAll geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes12 : sliceAll geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 44 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_planes_all : sliceLedger geometryD6Chunk189Packet.geometry.planes (fun G => G.check geometryD6Chunk189Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk189_planes01, geometryD6Chunk189_planes02, geometryD6Chunk189_planes03, geometryD6Chunk189_planes04, geometryD6Chunk189_planes05, geometryD6Chunk189_planes06, geometryD6Chunk189_planes07, geometryD6Chunk189_planes08, geometryD6Chunk189_planes09, geometryD6Chunk189_planes10, geometryD6Chunk189_planes11, geometryD6Chunk189_planes12] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_pairs01 : sliceAll (List.range geometryD6Chunk189Packet.geometry.faces.length) geometryD6Chunk189Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_pairs02 : sliceAll (List.range geometryD6Chunk189Packet.geometry.faces.length) geometryD6Chunk189Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_pairs03 : sliceAll (List.range geometryD6Chunk189Packet.geometry.faces.length) geometryD6Chunk189Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_pairs04 : sliceAll (List.range geometryD6Chunk189Packet.geometry.faces.length) geometryD6Chunk189Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_pairs05 : sliceAll (List.range geometryD6Chunk189Packet.geometry.faces.length) geometryD6Chunk189Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_pairs06 : sliceAll (List.range geometryD6Chunk189Packet.geometry.faces.length) geometryD6Chunk189Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_pairs07 : sliceAll (List.range geometryD6Chunk189Packet.geometry.faces.length) geometryD6Chunk189Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_pairs08 : sliceAll (List.range geometryD6Chunk189Packet.geometry.faces.length) geometryD6Chunk189Packet.pairTests 35 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_pairs_all : sliceLedger (List.range geometryD6Chunk189Packet.geometry.faces.length) geometryD6Chunk189Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk189_pairs01, geometryD6Chunk189_pairs02, geometryD6Chunk189_pairs03, geometryD6Chunk189_pairs04, geometryD6Chunk189_pairs05, geometryD6Chunk189_pairs06, geometryD6Chunk189_pairs07, geometryD6Chunk189_pairs08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_rows01 : sliceAll (List.finRange geometryD6Chunk189Packet.masses.length) (geometryD6Chunk189Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_rows02 : sliceAll (List.finRange geometryD6Chunk189Packet.masses.length) (geometryD6Chunk189Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_rows03 : sliceAll (List.finRange geometryD6Chunk189Packet.masses.length) (geometryD6Chunk189Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_rows04 : sliceAll (List.finRange geometryD6Chunk189Packet.masses.length) (geometryD6Chunk189Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_rows05 : sliceAll (List.finRange geometryD6Chunk189Packet.masses.length) (geometryD6Chunk189Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_rows06 : sliceAll (List.finRange geometryD6Chunk189Packet.masses.length) (geometryD6Chunk189Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_rows07 : sliceAll (List.finRange geometryD6Chunk189Packet.masses.length) (geometryD6Chunk189Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_rows08 : sliceAll (List.finRange geometryD6Chunk189Packet.masses.length) (geometryD6Chunk189Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_rows09 : sliceAll (List.finRange geometryD6Chunk189Packet.masses.length) (geometryD6Chunk189Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_rows10 : sliceAll (List.finRange geometryD6Chunk189Packet.masses.length) (geometryD6Chunk189Packet.massTest compactGrid [2, 3, 4, 5]) 36 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_rows_all : sliceLedger (List.finRange geometryD6Chunk189Packet.masses.length) (geometryD6Chunk189Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk189_rows01, geometryD6Chunk189_rows02, geometryD6Chunk189_rows03, geometryD6Chunk189_rows04, geometryD6Chunk189_rows05, geometryD6Chunk189_rows06, geometryD6Chunk189_rows07, geometryD6Chunk189_rows08, geometryD6Chunk189_rows09, geometryD6Chunk189_rows10] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_misc : geometryD6Chunk190Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_vertices01 : sliceAll geometryD6Chunk190Packet.geometry.vertices (geometryD6Chunk190Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_vertices02 : sliceAll geometryD6Chunk190Packet.geometry.vertices (geometryD6Chunk190Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_vertices03 : sliceAll geometryD6Chunk190Packet.geometry.vertices (geometryD6Chunk190Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_vertices04 : sliceAll geometryD6Chunk190Packet.geometry.vertices (geometryD6Chunk190Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_vertices_all : sliceLedger geometryD6Chunk190Packet.geometry.vertices (geometryD6Chunk190Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk190_vertices01, geometryD6Chunk190_vertices02, geometryD6Chunk190_vertices03, geometryD6Chunk190_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes01 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes02 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes03 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes04 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes05 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes06 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes07 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes08 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes09 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes10 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes11 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes12 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_planes_all : sliceLedger geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk190_planes01, geometryD6Chunk190_planes02, geometryD6Chunk190_planes03, geometryD6Chunk190_planes04, geometryD6Chunk190_planes05, geometryD6Chunk190_planes06, geometryD6Chunk190_planes07, geometryD6Chunk190_planes08, geometryD6Chunk190_planes09, geometryD6Chunk190_planes10, geometryD6Chunk190_planes11, geometryD6Chunk190_planes12] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_pairs01 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_pairs02 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_pairs03 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_pairs04 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_pairs05 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_pairs06 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_pairs07 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_pairs08 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_pairs09 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_pairs10 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_pairs11 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 50 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_pairs_all : sliceLedger (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk190_pairs01, geometryD6Chunk190_pairs02, geometryD6Chunk190_pairs03, geometryD6Chunk190_pairs04, geometryD6Chunk190_pairs05, geometryD6Chunk190_pairs06, geometryD6Chunk190_pairs07, geometryD6Chunk190_pairs08, geometryD6Chunk190_pairs09, geometryD6Chunk190_pairs10, geometryD6Chunk190_pairs11] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows01 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows02 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows03 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows04 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows05 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows06 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows07 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows08 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows09 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows10 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows11 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows12 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows13 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows14 : sliceAll (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 52 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_rows_all : sliceLedger (List.finRange geometryD6Chunk190Packet.masses.length) (geometryD6Chunk190Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk190_rows01, geometryD6Chunk190_rows02, geometryD6Chunk190_rows03, geometryD6Chunk190_rows04, geometryD6Chunk190_rows05, geometryD6Chunk190_rows06, geometryD6Chunk190_rows07, geometryD6Chunk190_rows08, geometryD6Chunk190_rows09, geometryD6Chunk190_rows10, geometryD6Chunk190_rows11, geometryD6Chunk190_rows12, geometryD6Chunk190_rows13, geometryD6Chunk190_rows14] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk191 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1267309830617690420000000⟩, ⟨0, 1267307907755406550000000⟩)
  | .score2 => (⟨0, 728910007388583636639848⟩, ⟨0, 728908901428914042843820⟩)
  | .score3 => (⟨397586784650261601918380, 0⟩, ⟨397587387901159107312232, 0⟩)
  | .score4 => (⟨762041116088680246360850, 0⟩, ⟨762042272319231573378940, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨728908901428914042843820, 0⟩, ⟨728910007388583636639848, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨149095047971224300000000, 0⟩, ⟨149095274190316520000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk191_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk162 compactSamplesD6Chunk162_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk191_ledger : (compactLinkedCheck geometryD6Chunk191 priceD6Chunk191_scores priceD6Chunk191 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk191) 146932807680000000000000 2216892888000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk191_checked : compactChargeCheck geometryD6Chunk191 priceD6Chunk191 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk191_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk191_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk191) 146932807680000000000000 2216892888000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk191_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_misc : geometryD6Chunk192Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_vertices01 : sliceAll geometryD6Chunk192Packet.geometry.vertices (geometryD6Chunk192Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_vertices02 : sliceAll geometryD6Chunk192Packet.geometry.vertices (geometryD6Chunk192Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_vertices03 : sliceAll geometryD6Chunk192Packet.geometry.vertices (geometryD6Chunk192Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_vertices_all : sliceLedger geometryD6Chunk192Packet.geometry.vertices (geometryD6Chunk192Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk192_vertices01, geometryD6Chunk192_vertices02, geometryD6Chunk192_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_planes01 : sliceAll geometryD6Chunk192Packet.geometry.planes (fun G => G.check geometryD6Chunk192Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_planes02 : sliceAll geometryD6Chunk192Packet.geometry.planes (fun G => G.check geometryD6Chunk192Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_planes03 : sliceAll geometryD6Chunk192Packet.geometry.planes (fun G => G.check geometryD6Chunk192Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_planes04 : sliceAll geometryD6Chunk192Packet.geometry.planes (fun G => G.check geometryD6Chunk192Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_planes05 : sliceAll geometryD6Chunk192Packet.geometry.planes (fun G => G.check geometryD6Chunk192Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_planes06 : sliceAll geometryD6Chunk192Packet.geometry.planes (fun G => G.check geometryD6Chunk192Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_planes07 : sliceAll geometryD6Chunk192Packet.geometry.planes (fun G => G.check geometryD6Chunk192Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_planes08 : sliceAll geometryD6Chunk192Packet.geometry.planes (fun G => G.check geometryD6Chunk192Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_planes09 : sliceAll geometryD6Chunk192Packet.geometry.planes (fun G => G.check geometryD6Chunk192Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_planes10 : sliceAll geometryD6Chunk192Packet.geometry.planes (fun G => G.check geometryD6Chunk192Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_planes11 : sliceAll geometryD6Chunk192Packet.geometry.planes (fun G => G.check geometryD6Chunk192Packet.geometry) 40 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_planes_all : sliceLedger geometryD6Chunk192Packet.geometry.planes (fun G => G.check geometryD6Chunk192Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk192_planes01, geometryD6Chunk192_planes02, geometryD6Chunk192_planes03, geometryD6Chunk192_planes04, geometryD6Chunk192_planes05, geometryD6Chunk192_planes06, geometryD6Chunk192_planes07, geometryD6Chunk192_planes08, geometryD6Chunk192_planes09, geometryD6Chunk192_planes10, geometryD6Chunk192_planes11] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_pairs01 : sliceAll (List.range geometryD6Chunk192Packet.geometry.faces.length) geometryD6Chunk192Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_pairs02 : sliceAll (List.range geometryD6Chunk192Packet.geometry.faces.length) geometryD6Chunk192Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_pairs03 : sliceAll (List.range geometryD6Chunk192Packet.geometry.faces.length) geometryD6Chunk192Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_pairs04 : sliceAll (List.range geometryD6Chunk192Packet.geometry.faces.length) geometryD6Chunk192Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_pairs05 : sliceAll (List.range geometryD6Chunk192Packet.geometry.faces.length) geometryD6Chunk192Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_pairs06 : sliceAll (List.range geometryD6Chunk192Packet.geometry.faces.length) geometryD6Chunk192Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_pairs07 : sliceAll (List.range geometryD6Chunk192Packet.geometry.faces.length) geometryD6Chunk192Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_pairs08 : sliceAll (List.range geometryD6Chunk192Packet.geometry.faces.length) geometryD6Chunk192Packet.pairTests 35 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_pairs_all : sliceLedger (List.range geometryD6Chunk192Packet.geometry.faces.length) geometryD6Chunk192Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk192_pairs01, geometryD6Chunk192_pairs02, geometryD6Chunk192_pairs03, geometryD6Chunk192_pairs04, geometryD6Chunk192_pairs05, geometryD6Chunk192_pairs06, geometryD6Chunk192_pairs07, geometryD6Chunk192_pairs08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_rows01 : sliceAll (List.finRange geometryD6Chunk192Packet.masses.length) (geometryD6Chunk192Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_rows02 : sliceAll (List.finRange geometryD6Chunk192Packet.masses.length) (geometryD6Chunk192Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_rows03 : sliceAll (List.finRange geometryD6Chunk192Packet.masses.length) (geometryD6Chunk192Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_rows04 : sliceAll (List.finRange geometryD6Chunk192Packet.masses.length) (geometryD6Chunk192Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_rows05 : sliceAll (List.finRange geometryD6Chunk192Packet.masses.length) (geometryD6Chunk192Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_rows06 : sliceAll (List.finRange geometryD6Chunk192Packet.masses.length) (geometryD6Chunk192Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_rows07 : sliceAll (List.finRange geometryD6Chunk192Packet.masses.length) (geometryD6Chunk192Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_rows08 : sliceAll (List.finRange geometryD6Chunk192Packet.masses.length) (geometryD6Chunk192Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_rows09 : sliceAll (List.finRange geometryD6Chunk192Packet.masses.length) (geometryD6Chunk192Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_rows10 : sliceAll (List.finRange geometryD6Chunk192Packet.masses.length) (geometryD6Chunk192Packet.massTest compactGrid [2, 3, 4, 5]) 36 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_rows_all : sliceLedger (List.finRange geometryD6Chunk192Packet.masses.length) (geometryD6Chunk192Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk192_rows01, geometryD6Chunk192_rows02, geometryD6Chunk192_rows03, geometryD6Chunk192_rows04, geometryD6Chunk192_rows05, geometryD6Chunk192_rows06, geometryD6Chunk192_rows07, geometryD6Chunk192_rows08, geometryD6Chunk192_rows09, geometryD6Chunk192_rows10] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk193 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 614949470096557490000000⟩, ⟨0, 614948881591922590000000⟩)
  | .score2 => (⟨0, 353696319528439611321956⟩, ⟨0, 353695981042216740238396⟩)
  | .score3 => (⟨192925134499827623592764, 0⟩, ⟨192925319128728074536804, 0⟩)
  | .score4 => (⟨369773067143394196825130, 0⟩, ⟨369773421015350694639430, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨353695981042216740238396, 0⟩, ⟨353696319528439611321956, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨72346927246108540000000, 0⟩, ⟨72346996481947940000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk193_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk163 compactSamplesD6Chunk163_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk193_ledger : (compactLinkedCheck geometryD6Chunk193 priceD6Chunk193_scores priceD6Chunk193 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk193) 146932807680000000000000 1074068553600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk193_checked : compactChargeCheck geometryD6Chunk193 priceD6Chunk193 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk193_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk193_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk193) 146932807680000000000000 1074068553600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk193_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_misc : geometryD6Chunk194Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_vertices01 : sliceAll geometryD6Chunk194Packet.geometry.vertices (geometryD6Chunk194Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_vertices02 : sliceAll geometryD6Chunk194Packet.geometry.vertices (geometryD6Chunk194Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_vertices03 : sliceAll geometryD6Chunk194Packet.geometry.vertices (geometryD6Chunk194Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_vertices_all : sliceLedger geometryD6Chunk194Packet.geometry.vertices (geometryD6Chunk194Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk194_vertices01, geometryD6Chunk194_vertices02, geometryD6Chunk194_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_planes01 : sliceAll geometryD6Chunk194Packet.geometry.planes (fun G => G.check geometryD6Chunk194Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_planes02 : sliceAll geometryD6Chunk194Packet.geometry.planes (fun G => G.check geometryD6Chunk194Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_planes03 : sliceAll geometryD6Chunk194Packet.geometry.planes (fun G => G.check geometryD6Chunk194Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_planes04 : sliceAll geometryD6Chunk194Packet.geometry.planes (fun G => G.check geometryD6Chunk194Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_planes_all : sliceLedger geometryD6Chunk194Packet.geometry.planes (fun G => G.check geometryD6Chunk194Packet.geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk194_planes01, geometryD6Chunk194_planes02, geometryD6Chunk194_planes03, geometryD6Chunk194_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_pairs01 : sliceAll (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_pairs02 : sliceAll (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_pairs03 : sliceAll (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_pairs04 : sliceAll (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_pairs05 : sliceAll (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_pairs06 : sliceAll (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_pairs_all : sliceLedger (List.range geometryD6Chunk194Packet.geometry.faces.length) geometryD6Chunk194Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk194_pairs01, geometryD6Chunk194_pairs02, geometryD6Chunk194_pairs03, geometryD6Chunk194_pairs04, geometryD6Chunk194_pairs05, geometryD6Chunk194_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_rows01 : sliceAll (List.finRange geometryD6Chunk194Packet.masses.length) (geometryD6Chunk194Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_rows02 : sliceAll (List.finRange geometryD6Chunk194Packet.masses.length) (geometryD6Chunk194Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_rows03 : sliceAll (List.finRange geometryD6Chunk194Packet.masses.length) (geometryD6Chunk194Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_rows04 : sliceAll (List.finRange geometryD6Chunk194Packet.masses.length) (geometryD6Chunk194Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_rows05 : sliceAll (List.finRange geometryD6Chunk194Packet.masses.length) (geometryD6Chunk194Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_rows06 : sliceAll (List.finRange geometryD6Chunk194Packet.masses.length) (geometryD6Chunk194Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_rows07 : sliceAll (List.finRange geometryD6Chunk194Packet.masses.length) (geometryD6Chunk194Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_rows08 : sliceAll (List.finRange geometryD6Chunk194Packet.masses.length) (geometryD6Chunk194Packet.massTest compactGrid [2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_rows_all : sliceLedger (List.finRange geometryD6Chunk194Packet.masses.length) (geometryD6Chunk194Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk194_rows01, geometryD6Chunk194_rows02, geometryD6Chunk194_rows03, geometryD6Chunk194_rows04, geometryD6Chunk194_rows05, geometryD6Chunk194_rows06, geometryD6Chunk194_rows07, geometryD6Chunk194_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_misc : geometryD6Chunk195Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_vertices01 : sliceAll geometryD6Chunk195Packet.geometry.vertices (geometryD6Chunk195Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_vertices02 : sliceAll geometryD6Chunk195Packet.geometry.vertices (geometryD6Chunk195Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_vertices03 : sliceAll geometryD6Chunk195Packet.geometry.vertices (geometryD6Chunk195Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_vertices_all : sliceLedger geometryD6Chunk195Packet.geometry.vertices (geometryD6Chunk195Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk195_vertices01, geometryD6Chunk195_vertices02, geometryD6Chunk195_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_planes01 : sliceAll geometryD6Chunk195Packet.geometry.planes (fun G => G.check geometryD6Chunk195Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_planes02 : sliceAll geometryD6Chunk195Packet.geometry.planes (fun G => G.check geometryD6Chunk195Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_planes03 : sliceAll geometryD6Chunk195Packet.geometry.planes (fun G => G.check geometryD6Chunk195Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_planes04 : sliceAll geometryD6Chunk195Packet.geometry.planes (fun G => G.check geometryD6Chunk195Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_planes05 : sliceAll geometryD6Chunk195Packet.geometry.planes (fun G => G.check geometryD6Chunk195Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_planes06 : sliceAll geometryD6Chunk195Packet.geometry.planes (fun G => G.check geometryD6Chunk195Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_planes07 : sliceAll geometryD6Chunk195Packet.geometry.planes (fun G => G.check geometryD6Chunk195Packet.geometry) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_planes_all : sliceLedger geometryD6Chunk195Packet.geometry.planes (fun G => G.check geometryD6Chunk195Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk195_planes01, geometryD6Chunk195_planes02, geometryD6Chunk195_planes03, geometryD6Chunk195_planes04, geometryD6Chunk195_planes05, geometryD6Chunk195_planes06, geometryD6Chunk195_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_pairs01 : sliceAll (List.range geometryD6Chunk195Packet.geometry.faces.length) geometryD6Chunk195Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_pairs02 : sliceAll (List.range geometryD6Chunk195Packet.geometry.faces.length) geometryD6Chunk195Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_pairs03 : sliceAll (List.range geometryD6Chunk195Packet.geometry.faces.length) geometryD6Chunk195Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_pairs04 : sliceAll (List.range geometryD6Chunk195Packet.geometry.faces.length) geometryD6Chunk195Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_pairs05 : sliceAll (List.range geometryD6Chunk195Packet.geometry.faces.length) geometryD6Chunk195Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_pairs06 : sliceAll (List.range geometryD6Chunk195Packet.geometry.faces.length) geometryD6Chunk195Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_pairs_all : sliceLedger (List.range geometryD6Chunk195Packet.geometry.faces.length) geometryD6Chunk195Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk195_pairs01, geometryD6Chunk195_pairs02, geometryD6Chunk195_pairs03, geometryD6Chunk195_pairs04, geometryD6Chunk195_pairs05, geometryD6Chunk195_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_rows01 : sliceAll (List.finRange geometryD6Chunk195Packet.masses.length) (geometryD6Chunk195Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_rows02 : sliceAll (List.finRange geometryD6Chunk195Packet.masses.length) (geometryD6Chunk195Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_rows03 : sliceAll (List.finRange geometryD6Chunk195Packet.masses.length) (geometryD6Chunk195Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_rows04 : sliceAll (List.finRange geometryD6Chunk195Packet.masses.length) (geometryD6Chunk195Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_rows05 : sliceAll (List.finRange geometryD6Chunk195Packet.masses.length) (geometryD6Chunk195Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_rows06 : sliceAll (List.finRange geometryD6Chunk195Packet.masses.length) (geometryD6Chunk195Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_rows07 : sliceAll (List.finRange geometryD6Chunk195Packet.masses.length) (geometryD6Chunk195Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_rows08 : sliceAll (List.finRange geometryD6Chunk195Packet.masses.length) (geometryD6Chunk195Packet.massTest compactGrid [2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_rows_all : sliceLedger (List.finRange geometryD6Chunk195Packet.masses.length) (geometryD6Chunk195Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk195_rows01, geometryD6Chunk195_rows02, geometryD6Chunk195_rows03, geometryD6Chunk195_rows04, geometryD6Chunk195_rows05, geometryD6Chunk195_rows06, geometryD6Chunk195_rows07, geometryD6Chunk195_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_misc : geometryD6Chunk197Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_vertices01 : sliceAll geometryD6Chunk197Packet.geometry.vertices (geometryD6Chunk197Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_vertices02 : sliceAll geometryD6Chunk197Packet.geometry.vertices (geometryD6Chunk197Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_vertices03 : sliceAll geometryD6Chunk197Packet.geometry.vertices (geometryD6Chunk197Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_vertices_all : sliceLedger geometryD6Chunk197Packet.geometry.vertices (geometryD6Chunk197Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk197_vertices01, geometryD6Chunk197_vertices02, geometryD6Chunk197_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_planes01 : sliceAll geometryD6Chunk197Packet.geometry.planes (fun G => G.check geometryD6Chunk197Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_planes02 : sliceAll geometryD6Chunk197Packet.geometry.planes (fun G => G.check geometryD6Chunk197Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_planes03 : sliceAll geometryD6Chunk197Packet.geometry.planes (fun G => G.check geometryD6Chunk197Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_planes04 : sliceAll geometryD6Chunk197Packet.geometry.planes (fun G => G.check geometryD6Chunk197Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_planes05 : sliceAll geometryD6Chunk197Packet.geometry.planes (fun G => G.check geometryD6Chunk197Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_planes06 : sliceAll geometryD6Chunk197Packet.geometry.planes (fun G => G.check geometryD6Chunk197Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_planes07 : sliceAll geometryD6Chunk197Packet.geometry.planes (fun G => G.check geometryD6Chunk197Packet.geometry) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_planes_all : sliceLedger geometryD6Chunk197Packet.geometry.planes (fun G => G.check geometryD6Chunk197Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk197_planes01, geometryD6Chunk197_planes02, geometryD6Chunk197_planes03, geometryD6Chunk197_planes04, geometryD6Chunk197_planes05, geometryD6Chunk197_planes06, geometryD6Chunk197_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_pairs01 : sliceAll (List.range geometryD6Chunk197Packet.geometry.faces.length) geometryD6Chunk197Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_pairs02 : sliceAll (List.range geometryD6Chunk197Packet.geometry.faces.length) geometryD6Chunk197Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_pairs03 : sliceAll (List.range geometryD6Chunk197Packet.geometry.faces.length) geometryD6Chunk197Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_pairs04 : sliceAll (List.range geometryD6Chunk197Packet.geometry.faces.length) geometryD6Chunk197Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_pairs05 : sliceAll (List.range geometryD6Chunk197Packet.geometry.faces.length) geometryD6Chunk197Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_pairs_all : sliceLedger (List.range geometryD6Chunk197Packet.geometry.faces.length) geometryD6Chunk197Packet.pairTests 0 [5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk197_pairs01, geometryD6Chunk197_pairs02, geometryD6Chunk197_pairs03, geometryD6Chunk197_pairs04, geometryD6Chunk197_pairs05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_rows01 : sliceAll (List.finRange geometryD6Chunk197Packet.masses.length) (geometryD6Chunk197Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_rows02 : sliceAll (List.finRange geometryD6Chunk197Packet.masses.length) (geometryD6Chunk197Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_rows03 : sliceAll (List.finRange geometryD6Chunk197Packet.masses.length) (geometryD6Chunk197Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_rows04 : sliceAll (List.finRange geometryD6Chunk197Packet.masses.length) (geometryD6Chunk197Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_rows05 : sliceAll (List.finRange geometryD6Chunk197Packet.masses.length) (geometryD6Chunk197Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_rows06 : sliceAll (List.finRange geometryD6Chunk197Packet.masses.length) (geometryD6Chunk197Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_rows07 : sliceAll (List.finRange geometryD6Chunk197Packet.masses.length) (geometryD6Chunk197Packet.massTest compactGrid [2, 3, 4, 5]) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_rows_all : sliceLedger (List.finRange geometryD6Chunk197Packet.masses.length) (geometryD6Chunk197Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk197_rows01, geometryD6Chunk197_rows02, geometryD6Chunk197_rows03, geometryD6Chunk197_rows04, geometryD6Chunk197_rows05, geometryD6Chunk197_rows06, geometryD6Chunk197_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk198 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5359527649911247020000000⟩, ⟨0, 5359526144026387560000000⟩)
  | .score2 => (⟨0, 2779013463586511061870856⟩, ⟨0, 2779012682757570078662768⟩)
  | .score3 => (⟨595502845341530350817916, 0⟩, ⟨595503012662053558763922, 0⟩)
  | .score4 => (⟨2779012623207279589480684, 0⟩, ⟨2779013404036203840634778, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2779012682757570078662768, 0⟩, ⟨2779013463586511061870856, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨59550290489182084, 0⟩, ⟨59550307221236078, 0⟩)
  | .rough => (⟨595502904891820840000000, 0⟩, ⟨595503072212360780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk198_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk165 compactSamplesD6Chunk165_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk198_ledger : (compactLinkedCheck geometryD6Chunk198 priceD6Chunk198_scores priceD6Chunk198 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk198) 146932807680000000000000 8470226440320) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk198_checked : compactChargeCheck geometryD6Chunk198 priceD6Chunk198 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk198_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk198_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk198) 146932807680000000000000 8470226440320 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk198_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_misc : geometryD6Chunk199Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_vertices01 : sliceAll geometryD6Chunk199Packet.geometry.vertices (geometryD6Chunk199Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_vertices02 : sliceAll geometryD6Chunk199Packet.geometry.vertices (geometryD6Chunk199Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_vertices03 : sliceAll geometryD6Chunk199Packet.geometry.vertices (geometryD6Chunk199Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_vertices_all : sliceLedger geometryD6Chunk199Packet.geometry.vertices (geometryD6Chunk199Packet.vertexTest compactGrid) 0 [7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk199_vertices01, geometryD6Chunk199_vertices02, geometryD6Chunk199_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes01 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes02 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes03 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes04 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes05 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes06 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes07 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes08 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes09 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes10 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes11 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes12 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes13 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_planes_all : sliceLedger geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk199_planes01, geometryD6Chunk199_planes02, geometryD6Chunk199_planes03, geometryD6Chunk199_planes04, geometryD6Chunk199_planes05, geometryD6Chunk199_planes06, geometryD6Chunk199_planes07, geometryD6Chunk199_planes08, geometryD6Chunk199_planes09, geometryD6Chunk199_planes10, geometryD6Chunk199_planes11, geometryD6Chunk199_planes12, geometryD6Chunk199_planes13] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_pairs01 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_pairs02 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_pairs03 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_pairs04 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_pairs05 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_pairs06 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_pairs07 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_pairs08 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_pairs09 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_pairs_all : sliceLedger (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk199_pairs01, geometryD6Chunk199_pairs02, geometryD6Chunk199_pairs03, geometryD6Chunk199_pairs04, geometryD6Chunk199_pairs05, geometryD6Chunk199_pairs06, geometryD6Chunk199_pairs07, geometryD6Chunk199_pairs08, geometryD6Chunk199_pairs09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows01 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows02 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows03 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows04 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows05 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows06 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows07 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows08 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows09 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows10 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows11 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows12 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 44 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_rows_all : sliceLedger (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk199_rows01, geometryD6Chunk199_rows02, geometryD6Chunk199_rows03, geometryD6Chunk199_rows04, geometryD6Chunk199_rows05, geometryD6Chunk199_rows06, geometryD6Chunk199_rows07, geometryD6Chunk199_rows08, geometryD6Chunk199_rows09, geometryD6Chunk199_rows10, geometryD6Chunk199_rows11, geometryD6Chunk199_rows12] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_misc : geometryD6Chunk196Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_vertices01 : sliceAll geometryD6Chunk196Packet.geometry.vertices (geometryD6Chunk196Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_vertices02 : sliceAll geometryD6Chunk196Packet.geometry.vertices (geometryD6Chunk196Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_vertices03 : sliceAll geometryD6Chunk196Packet.geometry.vertices (geometryD6Chunk196Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_vertices04 : sliceAll geometryD6Chunk196Packet.geometry.vertices (geometryD6Chunk196Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_vertices_all : sliceLedger geometryD6Chunk196Packet.geometry.vertices (geometryD6Chunk196Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk196_vertices01, geometryD6Chunk196_vertices02, geometryD6Chunk196_vertices03, geometryD6Chunk196_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes01 : sliceAll geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes02 : sliceAll geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes03 : sliceAll geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes04 : sliceAll geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes05 : sliceAll geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes06 : sliceAll geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes07 : sliceAll geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes08 : sliceAll geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes09 : sliceAll geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes10 : sliceAll geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes11 : sliceAll geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes12 : sliceAll geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_planes_all : sliceLedger geometryD6Chunk196Packet.geometry.planes (fun G => G.check geometryD6Chunk196Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk196_planes01, geometryD6Chunk196_planes02, geometryD6Chunk196_planes03, geometryD6Chunk196_planes04, geometryD6Chunk196_planes05, geometryD6Chunk196_planes06, geometryD6Chunk196_planes07, geometryD6Chunk196_planes08, geometryD6Chunk196_planes09, geometryD6Chunk196_planes10, geometryD6Chunk196_planes11, geometryD6Chunk196_planes12] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_pairs01 : sliceAll (List.range geometryD6Chunk196Packet.geometry.faces.length) geometryD6Chunk196Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_pairs02 : sliceAll (List.range geometryD6Chunk196Packet.geometry.faces.length) geometryD6Chunk196Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_pairs03 : sliceAll (List.range geometryD6Chunk196Packet.geometry.faces.length) geometryD6Chunk196Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_pairs04 : sliceAll (List.range geometryD6Chunk196Packet.geometry.faces.length) geometryD6Chunk196Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_pairs05 : sliceAll (List.range geometryD6Chunk196Packet.geometry.faces.length) geometryD6Chunk196Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_pairs06 : sliceAll (List.range geometryD6Chunk196Packet.geometry.faces.length) geometryD6Chunk196Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_pairs07 : sliceAll (List.range geometryD6Chunk196Packet.geometry.faces.length) geometryD6Chunk196Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_pairs08 : sliceAll (List.range geometryD6Chunk196Packet.geometry.faces.length) geometryD6Chunk196Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_pairs09 : sliceAll (List.range geometryD6Chunk196Packet.geometry.faces.length) geometryD6Chunk196Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_pairs10 : sliceAll (List.range geometryD6Chunk196Packet.geometry.faces.length) geometryD6Chunk196Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_pairs_all : sliceLedger (List.range geometryD6Chunk196Packet.geometry.faces.length) geometryD6Chunk196Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk196_pairs01, geometryD6Chunk196_pairs02, geometryD6Chunk196_pairs03, geometryD6Chunk196_pairs04, geometryD6Chunk196_pairs05, geometryD6Chunk196_pairs06, geometryD6Chunk196_pairs07, geometryD6Chunk196_pairs08, geometryD6Chunk196_pairs09, geometryD6Chunk196_pairs10] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows01 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows02 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows03 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows04 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows05 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows06 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows07 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows08 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows09 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows10 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows11 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows12 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows13 : sliceAll (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_rows_all : sliceLedger (List.finRange geometryD6Chunk196Packet.masses.length) (geometryD6Chunk196Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk196_rows01, geometryD6Chunk196_rows02, geometryD6Chunk196_rows03, geometryD6Chunk196_rows04, geometryD6Chunk196_rows05, geometryD6Chunk196_rows06, geometryD6Chunk196_rows07, geometryD6Chunk196_rows08, geometryD6Chunk196_rows09, geometryD6Chunk196_rows10, geometryD6Chunk196_rows11, geometryD6Chunk196_rows12, geometryD6Chunk196_rows13] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_misc : geometryD6Chunk200Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_vertices01 : sliceAll geometryD6Chunk200Packet.geometry.vertices (geometryD6Chunk200Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_vertices02 : sliceAll geometryD6Chunk200Packet.geometry.vertices (geometryD6Chunk200Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_vertices03 : sliceAll geometryD6Chunk200Packet.geometry.vertices (geometryD6Chunk200Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_vertices04 : sliceAll geometryD6Chunk200Packet.geometry.vertices (geometryD6Chunk200Packet.vertexTest compactGrid) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_vertices_all : sliceLedger geometryD6Chunk200Packet.geometry.vertices (geometryD6Chunk200Packet.vertexTest compactGrid) 0 [7, 7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk200_vertices01, geometryD6Chunk200_vertices02, geometryD6Chunk200_vertices03, geometryD6Chunk200_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes01 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes02 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes03 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes04 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes05 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes06 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes07 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes08 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes09 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes10 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes11 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes12 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes13 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes14 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes15 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes16 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes17 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 64 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes18 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 68 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes19 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 72 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes20 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 76 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes21 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 80 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes22 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 84 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes23 : sliceAll geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 88 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_planes_all : sliceLedger geometryD6Chunk200Packet.geometry.planes (fun G => G.check geometryD6Chunk200Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk200_planes01, geometryD6Chunk200_planes02, geometryD6Chunk200_planes03, geometryD6Chunk200_planes04, geometryD6Chunk200_planes05, geometryD6Chunk200_planes06, geometryD6Chunk200_planes07, geometryD6Chunk200_planes08, geometryD6Chunk200_planes09, geometryD6Chunk200_planes10, geometryD6Chunk200_planes11, geometryD6Chunk200_planes12, geometryD6Chunk200_planes13, geometryD6Chunk200_planes14, geometryD6Chunk200_planes15, geometryD6Chunk200_planes16, geometryD6Chunk200_planes17, geometryD6Chunk200_planes18, geometryD6Chunk200_planes19, geometryD6Chunk200_planes20, geometryD6Chunk200_planes21, geometryD6Chunk200_planes22, geometryD6Chunk200_planes23] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs01 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs02 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs03 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs04 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs05 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs06 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs07 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs08 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs09 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs10 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs11 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 50 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs12 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 55 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs13 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 60 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs14 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 65 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs15 : sliceAll (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 70 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_pairs_all : sliceLedger (List.range geometryD6Chunk200Packet.geometry.faces.length) geometryD6Chunk200Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk200_pairs01, geometryD6Chunk200_pairs02, geometryD6Chunk200_pairs03, geometryD6Chunk200_pairs04, geometryD6Chunk200_pairs05, geometryD6Chunk200_pairs06, geometryD6Chunk200_pairs07, geometryD6Chunk200_pairs08, geometryD6Chunk200_pairs09, geometryD6Chunk200_pairs10, geometryD6Chunk200_pairs11, geometryD6Chunk200_pairs12, geometryD6Chunk200_pairs13, geometryD6Chunk200_pairs14, geometryD6Chunk200_pairs15] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows01 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows02 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows03 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows04 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows05 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows06 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows07 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows08 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows09 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows10 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows11 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows12 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows13 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows14 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows15 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows16 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows17 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 64 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows18 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 68 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows19 : sliceAll (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 72 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_rows_all : sliceLedger (List.finRange geometryD6Chunk200Packet.masses.length) (geometryD6Chunk200Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk200_rows01, geometryD6Chunk200_rows02, geometryD6Chunk200_rows03, geometryD6Chunk200_rows04, geometryD6Chunk200_rows05, geometryD6Chunk200_rows06, geometryD6Chunk200_rows07, geometryD6Chunk200_rows08, geometryD6Chunk200_rows09, geometryD6Chunk200_rows10, geometryD6Chunk200_rows11, geometryD6Chunk200_rows12, geometryD6Chunk200_rows13, geometryD6Chunk200_rows14, geometryD6Chunk200_rows15, geometryD6Chunk200_rows16, geometryD6Chunk200_rows17, geometryD6Chunk200_rows18, geometryD6Chunk200_rows19] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_misc : geometryD6Chunk202Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_vertices01 : sliceAll geometryD6Chunk202Packet.geometry.vertices (geometryD6Chunk202Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_vertices02 : sliceAll geometryD6Chunk202Packet.geometry.vertices (geometryD6Chunk202Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_vertices03 : sliceAll geometryD6Chunk202Packet.geometry.vertices (geometryD6Chunk202Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_vertices_all : sliceLedger geometryD6Chunk202Packet.geometry.vertices (geometryD6Chunk202Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk202_vertices01, geometryD6Chunk202_vertices02, geometryD6Chunk202_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_planes01 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_planes02 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_planes03 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_planes04 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_planes05 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_planes06 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_planes07 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_planes08 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_planes09 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_planes_all : sliceLedger geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk202_planes01, geometryD6Chunk202_planes02, geometryD6Chunk202_planes03, geometryD6Chunk202_planes04, geometryD6Chunk202_planes05, geometryD6Chunk202_planes06, geometryD6Chunk202_planes07, geometryD6Chunk202_planes08, geometryD6Chunk202_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_pairs01 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_pairs02 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_pairs03 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_pairs04 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_pairs05 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_pairs06 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_pairs07 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 30 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_pairs_all : sliceLedger (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk202_pairs01, geometryD6Chunk202_pairs02, geometryD6Chunk202_pairs03, geometryD6Chunk202_pairs04, geometryD6Chunk202_pairs05, geometryD6Chunk202_pairs06, geometryD6Chunk202_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_rows01 : sliceAll (List.finRange geometryD6Chunk202Packet.masses.length) (geometryD6Chunk202Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_rows02 : sliceAll (List.finRange geometryD6Chunk202Packet.masses.length) (geometryD6Chunk202Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_rows03 : sliceAll (List.finRange geometryD6Chunk202Packet.masses.length) (geometryD6Chunk202Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_rows04 : sliceAll (List.finRange geometryD6Chunk202Packet.masses.length) (geometryD6Chunk202Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_rows05 : sliceAll (List.finRange geometryD6Chunk202Packet.masses.length) (geometryD6Chunk202Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_rows06 : sliceAll (List.finRange geometryD6Chunk202Packet.masses.length) (geometryD6Chunk202Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_rows07 : sliceAll (List.finRange geometryD6Chunk202Packet.masses.length) (geometryD6Chunk202Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_rows08 : sliceAll (List.finRange geometryD6Chunk202Packet.masses.length) (geometryD6Chunk202Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_rows_all : sliceLedger (List.finRange geometryD6Chunk202Packet.masses.length) (geometryD6Chunk202Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk202_rows01, geometryD6Chunk202_rows02, geometryD6Chunk202_rows03, geometryD6Chunk202_rows04, geometryD6Chunk202_rows05, geometryD6Chunk202_rows06, geometryD6Chunk202_rows07, geometryD6Chunk202_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk203 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 74099541751568310000000⟩, ⟨0, 74099428645453710000000⟩)
  | .score2 => (⟨0, 38133085896317499052452⟩, ⟨0, 38133027689679758958132⟩)
  | .score3 => (⟨12999899242364309505588, 0⟩, ⟨12999919085541515778468, 0⟩)
  | .score4 => (⟨39866346704668483051710, 0⟩, ⟨39866407557061834646310, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨38133027689679758958132, 0⟩, ⟨38133085896317499052452, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨7799939857416180000000, 0⟩, ⟨7799951763322980000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk203_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk168 compactSamplesD6Chunk168_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk203_ledger : (compactLinkedCheck geometryD6Chunk203 priceD6Chunk203_scores priceD6Chunk203 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk203) 146932807680000000000000 118037001600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk203_checked : compactChargeCheck geometryD6Chunk203 priceD6Chunk203 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk203_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk203_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk203) 146932807680000000000000 118037001600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk203_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_misc : geometryD6Chunk201Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_vertices01 : sliceAll geometryD6Chunk201Packet.geometry.vertices (geometryD6Chunk201Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_vertices02 : sliceAll geometryD6Chunk201Packet.geometry.vertices (geometryD6Chunk201Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_vertices03 : sliceAll geometryD6Chunk201Packet.geometry.vertices (geometryD6Chunk201Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_vertices_all : sliceLedger geometryD6Chunk201Packet.geometry.vertices (geometryD6Chunk201Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk201_vertices01, geometryD6Chunk201_vertices02, geometryD6Chunk201_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_planes01 : sliceAll geometryD6Chunk201Packet.geometry.planes (fun G => G.check geometryD6Chunk201Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_planes02 : sliceAll geometryD6Chunk201Packet.geometry.planes (fun G => G.check geometryD6Chunk201Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_planes03 : sliceAll geometryD6Chunk201Packet.geometry.planes (fun G => G.check geometryD6Chunk201Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_planes04 : sliceAll geometryD6Chunk201Packet.geometry.planes (fun G => G.check geometryD6Chunk201Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_planes05 : sliceAll geometryD6Chunk201Packet.geometry.planes (fun G => G.check geometryD6Chunk201Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_planes06 : sliceAll geometryD6Chunk201Packet.geometry.planes (fun G => G.check geometryD6Chunk201Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_planes07 : sliceAll geometryD6Chunk201Packet.geometry.planes (fun G => G.check geometryD6Chunk201Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_planes08 : sliceAll geometryD6Chunk201Packet.geometry.planes (fun G => G.check geometryD6Chunk201Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_planes09 : sliceAll geometryD6Chunk201Packet.geometry.planes (fun G => G.check geometryD6Chunk201Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_planes_all : sliceLedger geometryD6Chunk201Packet.geometry.planes (fun G => G.check geometryD6Chunk201Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk201_planes01, geometryD6Chunk201_planes02, geometryD6Chunk201_planes03, geometryD6Chunk201_planes04, geometryD6Chunk201_planes05, geometryD6Chunk201_planes06, geometryD6Chunk201_planes07, geometryD6Chunk201_planes08, geometryD6Chunk201_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_pairs01 : sliceAll (List.range geometryD6Chunk201Packet.geometry.faces.length) geometryD6Chunk201Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_pairs02 : sliceAll (List.range geometryD6Chunk201Packet.geometry.faces.length) geometryD6Chunk201Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_pairs03 : sliceAll (List.range geometryD6Chunk201Packet.geometry.faces.length) geometryD6Chunk201Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_pairs04 : sliceAll (List.range geometryD6Chunk201Packet.geometry.faces.length) geometryD6Chunk201Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_pairs05 : sliceAll (List.range geometryD6Chunk201Packet.geometry.faces.length) geometryD6Chunk201Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_pairs06 : sliceAll (List.range geometryD6Chunk201Packet.geometry.faces.length) geometryD6Chunk201Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_pairs07 : sliceAll (List.range geometryD6Chunk201Packet.geometry.faces.length) geometryD6Chunk201Packet.pairTests 30 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_pairs_all : sliceLedger (List.range geometryD6Chunk201Packet.geometry.faces.length) geometryD6Chunk201Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk201_pairs01, geometryD6Chunk201_pairs02, geometryD6Chunk201_pairs03, geometryD6Chunk201_pairs04, geometryD6Chunk201_pairs05, geometryD6Chunk201_pairs06, geometryD6Chunk201_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_rows01 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_rows02 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_rows03 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_rows04 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_rows05 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_rows06 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_rows07 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_rows08 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_rows09 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 32 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_rows_all : sliceLedger (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk201_rows01, geometryD6Chunk201_rows02, geometryD6Chunk201_rows03, geometryD6Chunk201_rows04, geometryD6Chunk201_rows05, geometryD6Chunk201_rows06, geometryD6Chunk201_rows07, geometryD6Chunk201_rows08, geometryD6Chunk201_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_misc : geometryD6Chunk204Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_vertices01 : sliceAll geometryD6Chunk204Packet.geometry.vertices (geometryD6Chunk204Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_vertices02 : sliceAll geometryD6Chunk204Packet.geometry.vertices (geometryD6Chunk204Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_vertices03 : sliceAll geometryD6Chunk204Packet.geometry.vertices (geometryD6Chunk204Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_vertices04 : sliceAll geometryD6Chunk204Packet.geometry.vertices (geometryD6Chunk204Packet.vertexTest compactGrid) 21 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_vertices_all : sliceLedger geometryD6Chunk204Packet.geometry.vertices (geometryD6Chunk204Packet.vertexTest compactGrid) 0 [7, 7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk204_vertices01, geometryD6Chunk204_vertices02, geometryD6Chunk204_vertices03, geometryD6Chunk204_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes01 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes02 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes03 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes04 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes05 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes06 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes07 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes08 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes09 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes10 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes11 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes12 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes13 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes14 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes15 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes16 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes17 : sliceAll geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 64 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_planes_all : sliceLedger geometryD6Chunk204Packet.geometry.planes (fun G => G.check geometryD6Chunk204Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk204_planes01, geometryD6Chunk204_planes02, geometryD6Chunk204_planes03, geometryD6Chunk204_planes04, geometryD6Chunk204_planes05, geometryD6Chunk204_planes06, geometryD6Chunk204_planes07, geometryD6Chunk204_planes08, geometryD6Chunk204_planes09, geometryD6Chunk204_planes10, geometryD6Chunk204_planes11, geometryD6Chunk204_planes12, geometryD6Chunk204_planes13, geometryD6Chunk204_planes14, geometryD6Chunk204_planes15, geometryD6Chunk204_planes16, geometryD6Chunk204_planes17] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_pairs01 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_pairs02 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_pairs03 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_pairs04 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_pairs05 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_pairs06 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_pairs07 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_pairs08 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_pairs09 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_pairs10 : sliceAll (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_pairs_all : sliceLedger (List.range geometryD6Chunk204Packet.geometry.faces.length) geometryD6Chunk204Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk204_pairs01, geometryD6Chunk204_pairs02, geometryD6Chunk204_pairs03, geometryD6Chunk204_pairs04, geometryD6Chunk204_pairs05, geometryD6Chunk204_pairs06, geometryD6Chunk204_pairs07, geometryD6Chunk204_pairs08, geometryD6Chunk204_pairs09, geometryD6Chunk204_pairs10] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows01 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows02 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows03 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows04 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows05 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows06 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows07 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows08 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows09 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows10 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows11 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows12 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows13 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_rows_all : sliceLedger (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk204_rows01, geometryD6Chunk204_rows02, geometryD6Chunk204_rows03, geometryD6Chunk204_rows04, geometryD6Chunk204_rows05, geometryD6Chunk204_rows06, geometryD6Chunk204_rows07, geometryD6Chunk204_rows08, geometryD6Chunk204_rows09, geometryD6Chunk204_rows10, geometryD6Chunk204_rows11, geometryD6Chunk204_rows12, geometryD6Chunk204_rows13] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_misc : geometryD6Chunk205Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_vertices01 : sliceAll geometryD6Chunk205Packet.geometry.vertices (geometryD6Chunk205Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_vertices02 : sliceAll geometryD6Chunk205Packet.geometry.vertices (geometryD6Chunk205Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_vertices03 : sliceAll geometryD6Chunk205Packet.geometry.vertices (geometryD6Chunk205Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_vertices_all : sliceLedger geometryD6Chunk205Packet.geometry.vertices (geometryD6Chunk205Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk205_vertices01, geometryD6Chunk205_vertices02, geometryD6Chunk205_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_planes01 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_planes02 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_planes03 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_planes04 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_planes05 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_planes06 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_planes07 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_planes08 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_planes09 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_planes10 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_planes11 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 40 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_planes_all : sliceLedger geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk205_planes01, geometryD6Chunk205_planes02, geometryD6Chunk205_planes03, geometryD6Chunk205_planes04, geometryD6Chunk205_planes05, geometryD6Chunk205_planes06, geometryD6Chunk205_planes07, geometryD6Chunk205_planes08, geometryD6Chunk205_planes09, geometryD6Chunk205_planes10, geometryD6Chunk205_planes11] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_pairs01 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_pairs02 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_pairs03 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_pairs04 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_pairs05 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_pairs06 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_pairs07 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 30 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_pairs_all : sliceLedger (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk205_pairs01, geometryD6Chunk205_pairs02, geometryD6Chunk205_pairs03, geometryD6Chunk205_pairs04, geometryD6Chunk205_pairs05, geometryD6Chunk205_pairs06, geometryD6Chunk205_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_rows01 : sliceAll (List.finRange geometryD6Chunk205Packet.masses.length) (geometryD6Chunk205Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_rows02 : sliceAll (List.finRange geometryD6Chunk205Packet.masses.length) (geometryD6Chunk205Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_rows03 : sliceAll (List.finRange geometryD6Chunk205Packet.masses.length) (geometryD6Chunk205Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_rows04 : sliceAll (List.finRange geometryD6Chunk205Packet.masses.length) (geometryD6Chunk205Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_rows05 : sliceAll (List.finRange geometryD6Chunk205Packet.masses.length) (geometryD6Chunk205Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_rows06 : sliceAll (List.finRange geometryD6Chunk205Packet.masses.length) (geometryD6Chunk205Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_rows07 : sliceAll (List.finRange geometryD6Chunk205Packet.masses.length) (geometryD6Chunk205Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_rows08 : sliceAll (List.finRange geometryD6Chunk205Packet.masses.length) (geometryD6Chunk205Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_rows_all : sliceLedger (List.finRange geometryD6Chunk205Packet.masses.length) (geometryD6Chunk205Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk205_rows01, geometryD6Chunk205_rows02, geometryD6Chunk205_rows03, geometryD6Chunk205_rows04, geometryD6Chunk205_rows05, geometryD6Chunk205_rows06, geometryD6Chunk205_rows07, geometryD6Chunk205_rows08] <;> decide

end Goldbach.DS6.Finite

import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersChunks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock22
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SampleChecks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersLedger
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock4
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6Data225GeometryD6Part59
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock23
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock24
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock25
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock26
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock1
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock2
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock3

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD6DataBlock27 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_rows01 : sliceAll (List.finRange geometryD6Chunk279Packet.masses.length) (geometryD6Chunk279Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_rows02 : sliceAll (List.finRange geometryD6Chunk279Packet.masses.length) (geometryD6Chunk279Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_rows03 : sliceAll (List.finRange geometryD6Chunk279Packet.masses.length) (geometryD6Chunk279Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_rows04 : sliceAll (List.finRange geometryD6Chunk279Packet.masses.length) (geometryD6Chunk279Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_rows05 : sliceAll (List.finRange geometryD6Chunk279Packet.masses.length) (geometryD6Chunk279Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_rows06 : sliceAll (List.finRange geometryD6Chunk279Packet.masses.length) (geometryD6Chunk279Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_rows07 : sliceAll (List.finRange geometryD6Chunk279Packet.masses.length) (geometryD6Chunk279Packet.massTest compactGrid [2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_rows_all : sliceLedger (List.finRange geometryD6Chunk279Packet.masses.length) (geometryD6Chunk279Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk279_rows01, geometryD6Chunk279_rows02, geometryD6Chunk279_rows03, geometryD6Chunk279_rows04, geometryD6Chunk279_rows05, geometryD6Chunk279_rows06, geometryD6Chunk279_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_misc : geometryD6Chunk280Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_vertices01 : sliceAll geometryD6Chunk280Packet.geometry.vertices (geometryD6Chunk280Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_vertices02 : sliceAll geometryD6Chunk280Packet.geometry.vertices (geometryD6Chunk280Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_vertices03 : sliceAll geometryD6Chunk280Packet.geometry.vertices (geometryD6Chunk280Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_vertices_all : sliceLedger geometryD6Chunk280Packet.geometry.vertices (geometryD6Chunk280Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk280_vertices01, geometryD6Chunk280_vertices02, geometryD6Chunk280_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_planes01 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_planes02 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_planes03 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_planes04 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_planes05 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_planes06 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_planes07 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_planes08 : sliceAll geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 28 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_planes_all : sliceLedger geometryD6Chunk280Packet.geometry.planes (fun G => G.check geometryD6Chunk280Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk280_planes01, geometryD6Chunk280_planes02, geometryD6Chunk280_planes03, geometryD6Chunk280_planes04, geometryD6Chunk280_planes05, geometryD6Chunk280_planes06, geometryD6Chunk280_planes07, geometryD6Chunk280_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_pairs01 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_pairs02 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_pairs03 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_pairs04 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_pairs05 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_pairs06 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_pairs07 : sliceAll (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 30 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_pairs_all : sliceLedger (List.range geometryD6Chunk280Packet.geometry.faces.length) geometryD6Chunk280Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk280_pairs01, geometryD6Chunk280_pairs02, geometryD6Chunk280_pairs03, geometryD6Chunk280_pairs04, geometryD6Chunk280_pairs05, geometryD6Chunk280_pairs06, geometryD6Chunk280_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_rows01 : sliceAll (List.finRange geometryD6Chunk280Packet.masses.length) (geometryD6Chunk280Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_rows02 : sliceAll (List.finRange geometryD6Chunk280Packet.masses.length) (geometryD6Chunk280Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_rows03 : sliceAll (List.finRange geometryD6Chunk280Packet.masses.length) (geometryD6Chunk280Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_rows04 : sliceAll (List.finRange geometryD6Chunk280Packet.masses.length) (geometryD6Chunk280Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_rows05 : sliceAll (List.finRange geometryD6Chunk280Packet.masses.length) (geometryD6Chunk280Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_rows06 : sliceAll (List.finRange geometryD6Chunk280Packet.masses.length) (geometryD6Chunk280Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_rows07 : sliceAll (List.finRange geometryD6Chunk280Packet.masses.length) (geometryD6Chunk280Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_rows08 : sliceAll (List.finRange geometryD6Chunk280Packet.masses.length) (geometryD6Chunk280Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_rows09 : sliceAll (List.finRange geometryD6Chunk280Packet.masses.length) (geometryD6Chunk280Packet.massTest compactGrid [2, 3, 4, 5]) 32 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_rows_all : sliceLedger (List.finRange geometryD6Chunk280Packet.masses.length) (geometryD6Chunk280Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk280_rows01, geometryD6Chunk280_rows02, geometryD6Chunk280_rows03, geometryD6Chunk280_rows04, geometryD6Chunk280_rows05, geometryD6Chunk280_rows06, geometryD6Chunk280_rows07, geometryD6Chunk280_rows08, geometryD6Chunk280_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk281 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1505651969964642000000000⟩, ⟨0, 1505651342836137600000000⟩)
  | .score2 => (⟨0, 334589142634679670988200⟩, ⟨0, 334589003272866453360960⟩)
  | .score3 => (⟨388003308892314230735100, 0⟩, ⟨388003470178423955455848, 0⟩)
  | .score4 => (⟨419076672927435902184720, 0⟩, ⟨419076847339507238095864, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨334589003272866453360960, 0⟩, ⟨334589142634679670988200, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨150565134283613760000000, 0⟩, ⟨150565196996464200000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk281_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk235 compactSamplesD6Chunk235_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk235 compactSamplesD6Chunk235_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk281_ledger : (compactLinkedCheck geometryD6Chunk281 priceD6Chunk281_scores priceD6Chunk281 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk281) 146932807680000000000000 2271341800800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk281_checked : compactChargeCheck geometryD6Chunk281 priceD6Chunk281 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk281_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk281_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk281) 146932807680000000000000 2271341800800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk281_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk282 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 818287676424864400000000⟩, ⟨0, 818287528329348800000000⟩)
  | .score2 => (⟨0, 181841605859253859183240⟩, ⟨0, 181841572949157381968480⟩)
  | .score3 => (⟨163657489300119193413024, 0⟩, ⟨163657518919219351502712, 0⟩)
  | .score4 => (⟨207299512632018551528992, 0⟩, ⟨207299550149550157499096, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨181841572949157381968480, 0⟩, ⟨181841605859253859183240, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨81828752832934880000000, 0⟩, ⟨81828767642486440000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk282_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk236 compactSamplesD6Chunk236_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk282_ledger : (compactLinkedCheck geometryD6Chunk282 priceD6Chunk282_scores priceD6Chunk282 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk282) 146932807680000000000000 1233378154800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk282_checked : compactChargeCheck geometryD6Chunk282 priceD6Chunk282 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk282_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk282_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk282) 146932807680000000000000 1233378154800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk282_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_misc : geometryD6Chunk283Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_vertices01 : sliceAll geometryD6Chunk283Packet.geometry.vertices (geometryD6Chunk283Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_vertices02 : sliceAll geometryD6Chunk283Packet.geometry.vertices (geometryD6Chunk283Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_vertices03 : sliceAll geometryD6Chunk283Packet.geometry.vertices (geometryD6Chunk283Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_vertices_all : sliceLedger geometryD6Chunk283Packet.geometry.vertices (geometryD6Chunk283Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk283_vertices01, geometryD6Chunk283_vertices02, geometryD6Chunk283_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_planes01 : sliceAll geometryD6Chunk283Packet.geometry.planes (fun G => G.check geometryD6Chunk283Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_planes02 : sliceAll geometryD6Chunk283Packet.geometry.planes (fun G => G.check geometryD6Chunk283Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_planes03 : sliceAll geometryD6Chunk283Packet.geometry.planes (fun G => G.check geometryD6Chunk283Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_planes04 : sliceAll geometryD6Chunk283Packet.geometry.planes (fun G => G.check geometryD6Chunk283Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_planes05 : sliceAll geometryD6Chunk283Packet.geometry.planes (fun G => G.check geometryD6Chunk283Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_planes06 : sliceAll geometryD6Chunk283Packet.geometry.planes (fun G => G.check geometryD6Chunk283Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_planes07 : sliceAll geometryD6Chunk283Packet.geometry.planes (fun G => G.check geometryD6Chunk283Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_planes08 : sliceAll geometryD6Chunk283Packet.geometry.planes (fun G => G.check geometryD6Chunk283Packet.geometry) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_planes_all : sliceLedger geometryD6Chunk283Packet.geometry.planes (fun G => G.check geometryD6Chunk283Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk283_planes01, geometryD6Chunk283_planes02, geometryD6Chunk283_planes03, geometryD6Chunk283_planes04, geometryD6Chunk283_planes05, geometryD6Chunk283_planes06, geometryD6Chunk283_planes07, geometryD6Chunk283_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_pairs01 : sliceAll (List.range geometryD6Chunk283Packet.geometry.faces.length) geometryD6Chunk283Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_pairs02 : sliceAll (List.range geometryD6Chunk283Packet.geometry.faces.length) geometryD6Chunk283Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_pairs03 : sliceAll (List.range geometryD6Chunk283Packet.geometry.faces.length) geometryD6Chunk283Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_pairs04 : sliceAll (List.range geometryD6Chunk283Packet.geometry.faces.length) geometryD6Chunk283Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_pairs05 : sliceAll (List.range geometryD6Chunk283Packet.geometry.faces.length) geometryD6Chunk283Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_pairs06 : sliceAll (List.range geometryD6Chunk283Packet.geometry.faces.length) geometryD6Chunk283Packet.pairTests 25 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_pairs_all : sliceLedger (List.range geometryD6Chunk283Packet.geometry.faces.length) geometryD6Chunk283Packet.pairTests 0 [5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk283_pairs01, geometryD6Chunk283_pairs02, geometryD6Chunk283_pairs03, geometryD6Chunk283_pairs04, geometryD6Chunk283_pairs05, geometryD6Chunk283_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_rows01 : sliceAll (List.finRange geometryD6Chunk283Packet.masses.length) (geometryD6Chunk283Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_rows02 : sliceAll (List.finRange geometryD6Chunk283Packet.masses.length) (geometryD6Chunk283Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_rows03 : sliceAll (List.finRange geometryD6Chunk283Packet.masses.length) (geometryD6Chunk283Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_rows04 : sliceAll (List.finRange geometryD6Chunk283Packet.masses.length) (geometryD6Chunk283Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_rows05 : sliceAll (List.finRange geometryD6Chunk283Packet.masses.length) (geometryD6Chunk283Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_rows06 : sliceAll (List.finRange geometryD6Chunk283Packet.masses.length) (geometryD6Chunk283Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_rows07 : sliceAll (List.finRange geometryD6Chunk283Packet.masses.length) (geometryD6Chunk283Packet.massTest compactGrid [2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_rows_all : sliceLedger (List.finRange geometryD6Chunk283Packet.masses.length) (geometryD6Chunk283Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk283_rows01, geometryD6Chunk283_rows02, geometryD6Chunk283_rows03, geometryD6Chunk283_rows04, geometryD6Chunk283_rows05, geometryD6Chunk283_rows06, geometryD6Chunk283_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk284 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1938458789683250400000000⟩, ⟨0, 1938458474484482600000000⟩)
  | .score2 => (⟨0, 430768383006870238713840⟩, ⟨0, 430768312962738140785460⟩)
  | .score3 => (⟨581537484191590545465522, 0⟩, ⟨581537578751211429502488, 0⟩)
  | .score4 => (⟨575076001174006674770116, 0⟩, ⟨575076094682972354111664, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨430768312962738140785460, 0⟩, ⟨430768383006870238713840, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨193845847448448260000000, 0⟩, ⟨193845878968325040000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk284_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk237 compactSamplesD6Chunk237_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk284_ledger : (compactLinkedCheck geometryD6Chunk284 priceD6Chunk284_scores priceD6Chunk284 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk284) 146932807680000000000000 2965275158220) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk284_checked : compactChargeCheck geometryD6Chunk284 priceD6Chunk284 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk284_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk284_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk284) 146932807680000000000000 2965275158220 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk284_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk285 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1954500371363946400000000⟩, ⟨0, 1954499948137784200000000⟩)
  | .score2 => (⟨0, 434333176975276033295440⟩, ⟨0, 434333082925069494270820⟩)
  | .score3 => (⟨513345462012325378645662, 0⟩, ⟨513345568861739427036522, 0⟩)
  | .score4 => (⟨548199710510540434120356, 0⟩, ⟨548199827349651379513576, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨434333082925069494270820, 0⟩, ⟨434333176975276033295440, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨195449994813778420000000, 0⟩, ⟨195450037136394640000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk285_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk237 compactSamplesD6Chunk237_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk238 compactSamplesD6Chunk238_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk238 compactSamplesD6Chunk238_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk285_ledger : (compactLinkedCheck geometryD6Chunk285 priceD6Chunk285_scores priceD6Chunk285 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk285) 146932807680000000000000 2987946463320) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk285_checked : compactChargeCheck geometryD6Chunk285 priceD6Chunk285 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk285_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk285_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk285) 146932807680000000000000 2987946463320 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk285_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk286 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1318120299320934000000000⟩, ⟨0, 1318119802922399600000000⟩)
  | .score2 => (⟨0, 292915460967726527441400⟩, ⟨0, 292915350657001776151160⟩)
  | .score3 => (⟨385035978075127888793712, 0⟩, ⟨385036138947296734908552, 0⟩)
  | .score4 => (⟨386535566937040623804936, 0⟩, ⟨386535719381404925242536, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨292915350657001776151160, 0⟩, ⟨292915460967726527441400, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨131811980292239960000000, 0⟩, ⟨131812029932093400000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk286_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk239 compactSamplesD6Chunk239_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk239 compactSamplesD6Chunk239_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk286_ledger : (compactLinkedCheck geometryD6Chunk286 priceD6Chunk286_scores priceD6Chunk286 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk286) 146932807680000000000000 2024826837030) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk286_checked : compactChargeCheck geometryD6Chunk286 priceD6Chunk286 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk286_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk286_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk286) 146932807680000000000000 2024826837030 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk286_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk287 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1531698446331342000000000⟩, ⟨0, 1531697534562240000000000⟩)
  | .score2 => (⟨0, 340377245310488115058200⟩, ⟨0, 340377042695243553504000⟩)
  | .score3 => (⟨441023119916199591481734, 0⟩, ⟨441023366271561289276434, 0⟩)
  | .score4 => (⟨446392952421892880050312, 0⟩, ⟨446393211137408169413312, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨340377042695243553504000, 0⟩, ⟨340377245310488115058200, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨153169753456224000000000, 0⟩, ⟨153169844633134200000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk287_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk240 compactSamplesD6Chunk240_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk240 compactSamplesD6Chunk240_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk287_ledger : (compactLinkedCheck geometryD6Chunk287 priceD6Chunk287_scores priceD6Chunk287 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk287) 146932807680000000000000 2365452529650) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk287_checked : compactChargeCheck geometryD6Chunk287 priceD6Chunk287 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk287_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk287_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk287) 146932807680000000000000 2365452529650 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk287_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk288 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 622622672334100200000000⟩, ⟨0, 622622400654337400000000⟩)
  | .score2 => (⟨0, 138360517753695648054420⟩, ⟨0, 138360457380448231136540⟩)
  | .score3 => (⟨136266665819312322068640, 0⟩, ⟨136266728674188216580422, 0⟩)
  | .score4 => (⟨162819297120837111236100, 0⟩, ⟨162819369637913864577236, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨138360457380448231136540, 0⟩, ⟨138360517753695648054420, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62262240065433740000000, 0⟩, ⟨62262267233410020000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk288_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk241 compactSamplesD6Chunk241_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk241 compactSamplesD6Chunk241_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk242 compactSamplesD6Chunk242_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk288_ledger : (compactLinkedCheck geometryD6Chunk288 priceD6Chunk288_scores priceD6Chunk288 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk288) 146932807680000000000000 956532002220) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk288_checked : compactChargeCheck geometryD6Chunk288 priceD6Chunk288 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk288_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk288_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk288) 146932807680000000000000 956532002220 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk288_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk289 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 588873899764206200000000⟩, ⟨0, 588873702350199400000000⟩)
  | .score2 => (⟨0, 130860794640791406597020⟩, ⟨0, 130860750771036246086740⟩)
  | .score3 => (⟨196291214487609721660020, 0⟩, ⟨196291280292272074526460, 0⟩)
  | .score4 => (⟨183205145299243120553340, 0⟩, ⟨183205206716931931508820, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨130860750771036246086740, 0⟩, ⟨130860794640791406597020, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨58887370235019940000000, 0⟩, ⟨58887389976420620000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk289_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk242 compactSamplesD6Chunk242_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk289_ledger : (compactLinkedCheck geometryD6Chunk289 priceD6Chunk289_scores priceD6Chunk289 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk289) 146932807680000000000000 916231518630) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk289_checked : compactChargeCheck geometryD6Chunk289 priceD6Chunk289 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk289_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk289_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk289) 146932807680000000000000 916231518630 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk289_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk290 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1108431569635721000000000⟩, ⟨0, 1108431312629893000000000⟩)
  | .score2 => (⟨0, 246317991110746155634100⟩, ⟨0, 246317933998371345235300⟩)
  | .score3 => (⟨332529360536028521103210, 0⟩, ⟨332529437637769210928370, 0⟩)
  | .score4 => (⟨328834615357326172467380, 0⟩, ⟨328834691602386765761860, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨246317933998371345235300, 0⟩, ⟨246317991110746155634100, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨110843131262989300000000, 0⟩, ⟨110843156963572100000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk290_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk243 compactSamplesD6Chunk243_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk290_ledger : (compactLinkedCheck geometryD6Chunk290 priceD6Chunk290_scores priceD6Chunk290 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk290) 146932807680000000000000 1724240703870) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk290_checked : compactChargeCheck geometryD6Chunk290 priceD6Chunk290 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk290_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk290_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk290) 146932807680000000000000 1724240703870 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk290_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk291 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1539892550792989600000000⟩, ⟨0, 1539891342786979400000000⟩)
  | .score2 => (⟨0, 342198156411574814190160⟩, ⟨0, 342197887965942414924740⟩)
  | .score3 => (⟨402279381700572660481848, 0⟩, ⟨402279699147814422421164, 0⟩)
  | .score4 => (⟨430969637659308172208444, 0⟩, ⟨430969976554126332327872, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨342197887965942414924740, 0⟩, ⟨342198156411574814190160, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨153989134278697940000000, 0⟩, ⟨153989255079298960000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk291_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk243 compactSamplesD6Chunk243_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk244 compactSamplesD6Chunk244_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk291_ledger : (compactLinkedCheck geometryD6Chunk291 priceD6Chunk291_scores priceD6Chunk291 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk291) 146932807680000000000000 2396506199220) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk291_checked : compactChargeCheck geometryD6Chunk291 priceD6Chunk291 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk291_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk291_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk291) 146932807680000000000000 2396506199220 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk291_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk292 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2059051390516330400000000⟩, ⟨0, 2059050816271241600000000⟩)
  | .score2 => (⟨0, 456688648430096859065480⟩, ⟨0, 456688520828321177092280⟩)
  | .score3 => (⟨433199682733370667999006, 0⟩, ⟨433199805770424777625698, 0⟩)
  | .score4 => (⟨530895028210052753706728, 0⟩, ⟨530895177233632402711944, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨456688520828321177092280, 0⟩, ⟨456688648430096859065480, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨205905081627124160000000, 0⟩, ⟨205905139051633040000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk292_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk244 compactSamplesD6Chunk244_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk245 compactSamplesD6Chunk245_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk245 compactSamplesD6Chunk245_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk292_ledger : (compactLinkedCheck geometryD6Chunk292 priceD6Chunk292_scores priceD6Chunk292 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk292) 146932807680000000000000 3188642187330) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk292_checked : compactChargeCheck geometryD6Chunk292 priceD6Chunk292 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk292_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk292_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk292) 146932807680000000000000 3188642187330 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk292_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk293 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 628678575313637200000000⟩, ⟨0, 628677980630452000000000⟩)
  | .score2 => (⟨0, 55882471571767328070616⟩, ⟨0, 55882418711104509128560⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨104779684394341354348400, 0⟩, ⟨104779783508225377121240, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨55882418711104509128560, 0⟩, ⟨55882471571767328070616, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62867798063045200000000, 0⟩, ⟨62867857531363720000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk293_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk246 compactSamplesD6Chunk246_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk246 compactSamplesD6Chunk246_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk247 compactSamplesD6Chunk247_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk247 compactSamplesD6Chunk247_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk248 compactSamplesD6Chunk248_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk293_ledger : (compactLinkedCheck geometryD6Chunk293 priceD6Chunk293_scores priceD6Chunk293 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk293) 146932807680000000000000 983321965350) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk293_checked : compactChargeCheck geometryD6Chunk293 priceD6Chunk293 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk293_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk293_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk293) 146932807680000000000000 983321965350 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk293_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk015 : List (ChamberPacket 5) := [geometryD6Chunk015Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk015_checked : geometryD6Chunk015.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk015_misc
    geometryD6Chunk015_vertices_all geometryD6Chunk015_planes_all geometryD6Chunk015_pairs_all geometryD6Chunk015_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk072 : List (ChamberPacket 5) := [geometryD6Chunk072Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk072_checked : geometryD6Chunk072.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk072_misc
    geometryD6Chunk072_vertices_all geometryD6Chunk072_planes_all geometryD6Chunk072_pairs_all geometryD6Chunk072_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk075 : List (ChamberPacket 5) := [geometryD6Chunk075Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk075_checked : geometryD6Chunk075.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk075_misc
    geometryD6Chunk075_vertices_all geometryD6Chunk075_planes_all geometryD6Chunk075_pairs_all geometryD6Chunk075_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk082 : List (ChamberPacket 5) := [geometryD6Chunk082Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk082_checked : geometryD6Chunk082.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk082_misc
    geometryD6Chunk082_vertices_all geometryD6Chunk082_planes_all geometryD6Chunk082_pairs_all geometryD6Chunk082_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk090 : List (ChamberPacket 5) := [geometryD6Chunk090Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk090_checked : geometryD6Chunk090.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk090_misc
    geometryD6Chunk090_vertices_all geometryD6Chunk090_planes_all geometryD6Chunk090_pairs_all geometryD6Chunk090_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk108 : List (ChamberPacket 5) := [geometryD6Chunk108Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_checked : geometryD6Chunk108.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk108_misc
    geometryD6Chunk108_vertices_all geometryD6Chunk108_planes_all geometryD6Chunk108_pairs_all geometryD6Chunk108_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk117 : List (ChamberPacket 5) := [geometryD6Chunk117Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_checked : geometryD6Chunk117.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk117_misc
    geometryD6Chunk117_vertices_all geometryD6Chunk117_planes_all geometryD6Chunk117_pairs_all geometryD6Chunk117_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk120 : List (ChamberPacket 5) := [geometryD6Chunk120Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_checked : geometryD6Chunk120.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk120_misc
    geometryD6Chunk120_vertices_all geometryD6Chunk120_planes_all geometryD6Chunk120_pairs_all geometryD6Chunk120_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk148 : List (ChamberPacket 5) := [geometryD6Chunk148Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_checked : geometryD6Chunk148.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk148_misc
    geometryD6Chunk148_vertices_all geometryD6Chunk148_planes_all geometryD6Chunk148_pairs_all geometryD6Chunk148_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk150 : List (ChamberPacket 5) := [geometryD6Chunk150Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_checked : geometryD6Chunk150.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk150_misc
    geometryD6Chunk150_vertices_all geometryD6Chunk150_planes_all geometryD6Chunk150_pairs_all geometryD6Chunk150_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk153 : List (ChamberPacket 5) := [geometryD6Chunk153Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_checked : geometryD6Chunk153.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk153_misc
    geometryD6Chunk153_vertices_all geometryD6Chunk153_planes_all geometryD6Chunk153_pairs_all geometryD6Chunk153_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk161 : List (ChamberPacket 5) := [geometryD6Chunk161Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_checked : geometryD6Chunk161.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk161_misc
    geometryD6Chunk161_vertices_all geometryD6Chunk161_planes_all geometryD6Chunk161_pairs_all geometryD6Chunk161_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk171 : List (ChamberPacket 5) := [geometryD6Chunk171Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_checked : geometryD6Chunk171.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk171_misc
    geometryD6Chunk171_vertices_all geometryD6Chunk171_planes_all geometryD6Chunk171_pairs_all geometryD6Chunk171_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk173 : List (ChamberPacket 5) := [geometryD6Chunk173Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_checked : geometryD6Chunk173.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk173_misc
    geometryD6Chunk173_vertices_all geometryD6Chunk173_planes_all geometryD6Chunk173_pairs_all geometryD6Chunk173_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk174 : List (ChamberPacket 5) := [geometryD6Chunk174Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_checked : geometryD6Chunk174.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk174_misc
    geometryD6Chunk174_vertices_all geometryD6Chunk174_planes_all geometryD6Chunk174_pairs_all geometryD6Chunk174_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk175 : List (ChamberPacket 5) := [geometryD6Chunk175Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_checked : geometryD6Chunk175.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk175_misc
    geometryD6Chunk175_vertices_all geometryD6Chunk175_planes_all geometryD6Chunk175_pairs_all geometryD6Chunk175_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk176 : List (ChamberPacket 5) := [geometryD6Chunk176Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk176_checked : geometryD6Chunk176.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk176_misc
    geometryD6Chunk176_vertices_all geometryD6Chunk176_planes_all geometryD6Chunk176_pairs_all geometryD6Chunk176_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk182 : List (ChamberPacket 5) := [geometryD6Chunk182Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk182_checked : geometryD6Chunk182.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk182_misc
    geometryD6Chunk182_vertices_all geometryD6Chunk182_planes_all geometryD6Chunk182_pairs_all geometryD6Chunk182_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk184 : List (ChamberPacket 5) := [geometryD6Chunk184Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk184_checked : geometryD6Chunk184.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk184_misc
    geometryD6Chunk184_vertices_all geometryD6Chunk184_planes_all geometryD6Chunk184_pairs_all geometryD6Chunk184_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk185 : List (ChamberPacket 5) := [geometryD6Chunk185Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk185_checked : geometryD6Chunk185.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk185_misc
    geometryD6Chunk185_vertices_all geometryD6Chunk185_planes_all geometryD6Chunk185_pairs_all geometryD6Chunk185_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk187 : List (ChamberPacket 5) := [geometryD6Chunk187Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk187_checked : geometryD6Chunk187.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk187_misc
    geometryD6Chunk187_vertices_all geometryD6Chunk187_planes_all geometryD6Chunk187_pairs_all geometryD6Chunk187_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk189 : List (ChamberPacket 5) := [geometryD6Chunk189Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk189_checked : geometryD6Chunk189.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk189_misc
    geometryD6Chunk189_vertices_all geometryD6Chunk189_planes_all geometryD6Chunk189_pairs_all geometryD6Chunk189_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk190 : List (ChamberPacket 5) := [geometryD6Chunk190Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk190_checked : geometryD6Chunk190.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk190_misc
    geometryD6Chunk190_vertices_all geometryD6Chunk190_planes_all geometryD6Chunk190_pairs_all geometryD6Chunk190_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk192 : List (ChamberPacket 5) := [geometryD6Chunk192Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk192_checked : geometryD6Chunk192.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk192_misc
    geometryD6Chunk192_vertices_all geometryD6Chunk192_planes_all geometryD6Chunk192_pairs_all geometryD6Chunk192_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk194 : List (ChamberPacket 5) := [geometryD6Chunk194Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk194_checked : geometryD6Chunk194.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk194_misc
    geometryD6Chunk194_vertices_all geometryD6Chunk194_planes_all geometryD6Chunk194_pairs_all geometryD6Chunk194_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk195 : List (ChamberPacket 5) := [geometryD6Chunk195Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk195_checked : geometryD6Chunk195.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk195_misc
    geometryD6Chunk195_vertices_all geometryD6Chunk195_planes_all geometryD6Chunk195_pairs_all geometryD6Chunk195_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk197 : List (ChamberPacket 5) := [geometryD6Chunk197Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk197_checked : geometryD6Chunk197.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk197_misc
    geometryD6Chunk197_vertices_all geometryD6Chunk197_planes_all geometryD6Chunk197_pairs_all geometryD6Chunk197_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk199 : List (ChamberPacket 5) := [geometryD6Chunk199Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk199_checked : geometryD6Chunk199.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk199_misc
    geometryD6Chunk199_vertices_all geometryD6Chunk199_planes_all geometryD6Chunk199_pairs_all geometryD6Chunk199_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk196 : List (ChamberPacket 5) := [geometryD6Chunk196Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk196_checked : geometryD6Chunk196.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk196_misc
    geometryD6Chunk196_vertices_all geometryD6Chunk196_planes_all geometryD6Chunk196_pairs_all geometryD6Chunk196_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk200 : List (ChamberPacket 5) := [geometryD6Chunk200Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk200_checked : geometryD6Chunk200.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk200_misc
    geometryD6Chunk200_vertices_all geometryD6Chunk200_planes_all geometryD6Chunk200_pairs_all geometryD6Chunk200_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk202 : List (ChamberPacket 5) := [geometryD6Chunk202Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk202_checked : geometryD6Chunk202.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk202_misc
    geometryD6Chunk202_vertices_all geometryD6Chunk202_planes_all geometryD6Chunk202_pairs_all geometryD6Chunk202_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk201 : List (ChamberPacket 5) := [geometryD6Chunk201Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk201_checked : geometryD6Chunk201.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk201_misc
    geometryD6Chunk201_vertices_all geometryD6Chunk201_planes_all geometryD6Chunk201_pairs_all geometryD6Chunk201_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk204 : List (ChamberPacket 5) := [geometryD6Chunk204Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk204_checked : geometryD6Chunk204.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk204_misc
    geometryD6Chunk204_vertices_all geometryD6Chunk204_planes_all geometryD6Chunk204_pairs_all geometryD6Chunk204_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk205 : List (ChamberPacket 5) := [geometryD6Chunk205Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk205_checked : geometryD6Chunk205.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk205_misc
    geometryD6Chunk205_vertices_all geometryD6Chunk205_planes_all geometryD6Chunk205_pairs_all geometryD6Chunk205_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk234 : List (ChamberPacket 5) := [geometryD6Chunk234Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk234_checked : geometryD6Chunk234.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk234_misc
    geometryD6Chunk234_vertices_all geometryD6Chunk234_planes_all geometryD6Chunk234_pairs_all geometryD6Chunk234_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk235 : List (ChamberPacket 5) := [geometryD6Chunk235Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk235_checked : geometryD6Chunk235.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk235_misc
    geometryD6Chunk235_vertices_all geometryD6Chunk235_planes_all geometryD6Chunk235_pairs_all geometryD6Chunk235_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk249 : List (ChamberPacket 5) := [geometryD6Chunk249Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk249_checked : geometryD6Chunk249.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk249_misc
    geometryD6Chunk249_vertices_all geometryD6Chunk249_planes_all geometryD6Chunk249_pairs_all geometryD6Chunk249_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk250 : List (ChamberPacket 5) := [geometryD6Chunk250Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk250_checked : geometryD6Chunk250.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk250_misc
    geometryD6Chunk250_vertices_all geometryD6Chunk250_planes_all geometryD6Chunk250_pairs_all geometryD6Chunk250_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk251 : List (ChamberPacket 5) := [geometryD6Chunk251Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk251_checked : geometryD6Chunk251.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk251_misc
    geometryD6Chunk251_vertices_all geometryD6Chunk251_planes_all geometryD6Chunk251_pairs_all geometryD6Chunk251_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk260 : List (ChamberPacket 5) := [geometryD6Chunk260Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk260_checked : geometryD6Chunk260.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk260_misc
    geometryD6Chunk260_vertices_all geometryD6Chunk260_planes_all geometryD6Chunk260_pairs_all geometryD6Chunk260_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk261 : List (ChamberPacket 5) := [geometryD6Chunk261Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk261_checked : geometryD6Chunk261.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk261_misc
    geometryD6Chunk261_vertices_all geometryD6Chunk261_planes_all geometryD6Chunk261_pairs_all geometryD6Chunk261_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk267 : List (ChamberPacket 5) := [geometryD6Chunk267Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk267_checked : geometryD6Chunk267.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk267_misc
    geometryD6Chunk267_vertices_all geometryD6Chunk267_planes_all geometryD6Chunk267_pairs_all geometryD6Chunk267_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk268 : List (ChamberPacket 5) := [geometryD6Chunk268Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk268_checked : geometryD6Chunk268.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk268_misc
    geometryD6Chunk268_vertices_all geometryD6Chunk268_planes_all geometryD6Chunk268_pairs_all geometryD6Chunk268_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk266 : List (ChamberPacket 5) := [geometryD6Chunk266Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk266_checked : geometryD6Chunk266.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk266_misc
    geometryD6Chunk266_vertices_all geometryD6Chunk266_planes_all geometryD6Chunk266_pairs_all geometryD6Chunk266_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk269 : List (ChamberPacket 5) := [geometryD6Chunk269Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk269_checked : geometryD6Chunk269.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk269_misc
    geometryD6Chunk269_vertices_all geometryD6Chunk269_planes_all geometryD6Chunk269_pairs_all geometryD6Chunk269_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk279 : List (ChamberPacket 5) := [geometryD6Chunk279Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk279_checked : geometryD6Chunk279.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk279_misc
    geometryD6Chunk279_vertices_all geometryD6Chunk279_planes_all geometryD6Chunk279_pairs_all geometryD6Chunk279_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk280 : List (ChamberPacket 5) := [geometryD6Chunk280Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk280_checked : geometryD6Chunk280.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk280_misc
    geometryD6Chunk280_vertices_all geometryD6Chunk280_planes_all geometryD6Chunk280_pairs_all geometryD6Chunk280_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk283 : List (ChamberPacket 5) := [geometryD6Chunk283Packet]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk283_checked : geometryD6Chunk283.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk283_misc
    geometryD6Chunk283_vertices_all geometryD6Chunk283_planes_all geometryD6Chunk283_pairs_all geometryD6Chunk283_rows_all, rfl⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk015 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 178590626276629593645068⟩, ⟨0, 178590533496992324850456⟩)
  | .score3 => (⟨215265431320040700000000, 0⟩, ⟨215265543152668350000000, 0⟩)
  | .score4 => (⟨315722520664702073578836, 0⟩, ⟨315722684685831140612458, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨178590533496992324850456, 0⟩, ⟨178590626276629593645068, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨28702057509338760000000, 0⟩, ⟨28702072420355780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk015_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk019 compactSamplesD6Chunk019_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk015_ledger : (compactLinkedCheck geometryD6Chunk015 priceD6Chunk015_scores priceD6Chunk015 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk015) 146932807680000000000000 369035338050) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk015_checked : compactChargeCheck geometryD6Chunk015 priceD6Chunk015 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk015_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk015_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk015) 146932807680000000000000 369035338050 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk015_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk072 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2836489904844716280000000⟩, ⟨0, 2836488832075820640000000⟩)
  | .score2 => (⟨0, 2836489148447408321408992⟩, ⟨0, 2836488075678798753114496⟩)
  | .score3 => (⟨2127366624056865480000000, 0⟩, ⟨2127367428633537210000000, 0⟩)
  | .score4 => (⟨3046597865777099883619792, 0⟩, ⟨3046599018009885350662084, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2836488075678798753114496, 0⟩, ⟨2836489148447408321408992, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨472748138679303440000000, 0⟩, ⟨472748317474119380000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk072_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk062 compactSamplesD6Chunk062_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk072_ledger : (compactLinkedCheck geometryD6Chunk072 priceD6Chunk072_scores priceD6Chunk072 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk072) 146932807680000000000000 6719052299700) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk072_checked : compactChargeCheck geometryD6Chunk072 priceD6Chunk072 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk072_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk072_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk072) 146932807680000000000000 6719052299700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk072_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk075 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3171534962063153880000000⟩, ⟨0, 3171533304864626880000000⟩)
  | .score2 => (⟨0, 3288998362428262428850988⟩, ⟨0, 3288996643852460264008288⟩)
  | .score3 => (⟨3171533304864626880000000, 0⟩, ⟨3171534962063153880000000, 0⟩)
  | .score4 => (⟨3288996115263576119903808, 0⟩, ⟨3288997833839102084992008, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3288996643852460264008288, 0⟩, ⟨3288998362428262428850988, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨528588884144104480, 0⟩, ⟨528589160343858980, 0⟩)
  | .rough => (⟨528588884144104480000000, 0⟩, ⟨528589160343858980000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk075_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk064 compactSamplesD6Chunk064_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk075_ledger : (compactLinkedCheck geometryD6Chunk075 priceD6Chunk075_scores priceD6Chunk075 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk075) 146932807680000000000000 7646857319400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk075_checked : compactChargeCheck geometryD6Chunk075 priceD6Chunk075 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk075_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk075_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk075) 146932807680000000000000 7646857319400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk075_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk082 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2218465026708632800000000⟩, ⟨0, 2218464717683430160000000⟩)
  | .score2 => (⟨0, 1831113490264214703768480⟩, ⟨0, 1831113235195863130401456⟩)
  | .score3 => (⟨633847062195265760000000, 0⟩, ⟨633847150488180800000000, 0⟩)
  | .score4 => (⟨2112822695521469606312320, 0⟩, ⟨2112822989831068682425600, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1831113235195863130401456, 0⟩, ⟨1831113490264214703768480, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨316923531097632880000000, 0⟩, ⟨316923575244090400000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk082_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk069 compactSamplesD6Chunk069_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk082_ledger : (compactLinkedCheck geometryD6Chunk082 priceD6Chunk082_scores priceD6Chunk082 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk082) 146932807680000000000000 4436605353600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk082_checked : compactChargeCheck geometryD6Chunk082 priceD6Chunk082 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk082_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk082_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk082) 146932807680000000000000 4436605353600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk082_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk090 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2511611936842802500000000⟩, ⟨0, 2511610241424933180000000⟩)
  | .score2 => (⟨0, 2232543361804169239604500⟩, ⟨0, 2232541854766456083745644⟩)
  | .score3 => (⟨1794007315303523700000000, 0⟩, ⟨1794008526316287500000000, 0⟩)
  | .score4 => (⟨2232541495964993023040904, 0⟩, ⟨2232543003002463976347000, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2232541854766456083745644, 0⟩, ⟨2232543361804169239604500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨358801463060704740, 0⟩, ⟨358801705263257500, 0⟩)
  | .rough => (⟨358801463060704740000000, 0⟩, ⟨358801705263257500000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk090_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk074 compactSamplesD6Chunk074_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk090_ledger : (compactLinkedCheck geometryD6Chunk090 priceD6Chunk090_scores priceD6Chunk090 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk090) 146932807680000000000000 5229363888000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk090_checked : compactChargeCheck geometryD6Chunk090 priceD6Chunk090 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk090_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk090_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk090) 146932807680000000000000 5229363888000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk090_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk108 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 87321348940959131038250⟩, ⟨0, 87321334301205067838250⟩)
  | .score3 => (⟨107167122542138760000000, 0⟩, ⟨107167140509114760000000, 0⟩)
  | .score4 => (⟨133625722379808649630806, 0⟩, ⟨133625744782669620696406, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨87321334301205067838250, 0⟩, ⟨87321348940959131038250, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨17861187090356460000000, 0⟩, ⟨17861190084852460000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk108_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk095 compactSamplesD6Chunk095_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk108_ledger : (compactLinkedCheck geometryD6Chunk108 priceD6Chunk108_scores priceD6Chunk108 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk108) 146932807680000000000000 232646279850) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk108_checked : compactChargeCheck geometryD6Chunk108 priceD6Chunk108 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk108_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk108_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk108) 146932807680000000000000 232646279850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk108_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk117 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 78788722989295140000000⟩, ⟨0, 78788713182168930000000⟩)
  | .score2 => (⟨0, 256792801975551762504500⟩, ⟨0, 256792770011593936510250⟩)
  | .score3 => (⟨183840330758394170000000, 0⟩, ⟨183840353641688660000000, 0⟩)
  | .score4 => (⟨420789932241500193794222, 0⟩, ⟨420789984618799006229756, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨256792770011593936510250, 0⟩, ⟨256792801975551762504500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨52525808788112620000000, 0⟩, ⟨52525815326196760000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk117_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk105 compactSamplesD6Chunk105_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk117_ledger : (compactLinkedCheck geometryD6Chunk117 priceD6Chunk117_scores priceD6Chunk117 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk117) 146932807680000000000000 678050635140) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk117_checked : compactChargeCheck geometryD6Chunk117 priceD6Chunk117 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk117_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk117_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk117) 146932807680000000000000 678050635140 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk117_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk120 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 93569079639745470000000⟩, ⟨0, 93569039317154070000000⟩)
  | .score2 => (⟨0, 304965802558170754309750⟩, ⟨0, 304965671136428712264750⟩)
  | .score3 => (⟨280707117951462210000000, 0⟩, ⟨280707238919236410000000, 0⟩)
  | .score4 => (⟨466681578250758176462418, 0⟩, ⟨466681779362266117984778, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨304965671136428712264750, 0⟩, ⟨304965802558170754309750, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62379359544769380000000, 0⟩, ⟨62379386426496980000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk120_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk107 compactSamplesD6Chunk107_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk120_ledger : (compactLinkedCheck geometryD6Chunk120 priceD6Chunk120_scores priceD6Chunk120 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk120) 146932807680000000000000 816385578840) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk120_checked : compactChargeCheck geometryD6Chunk120 priceD6Chunk120 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk120_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk120_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk120) 146932807680000000000000 816385578840 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk120_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk148 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5588645392688947540000000⟩, ⟨0, 5588641220006227460000000⟩)
  | .score2 => (⟨0, 3725762424171692272791944⟩, ⟨0, 3725759642384086495838056⟩)
  | .score3 => (⟨2395131871593508625625322, 0⟩, ⟨2395133659886043335872178, 0⟩)
  | .score4 => (⟨3725759562546354781463378, 0⟩, ⟨3725762344333900948664122, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3725759642384086495838056, 0⟩, ⟨3725762424171692272791944, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨79837731714374678, 0⟩, ⟨79837791324127822, 0⟩)
  | .rough => (⟨798377317143746780000000, 0⟩, ⟨798377913241278220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk148_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk132 compactSamplesD6Chunk132_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk148_ledger : (compactLinkedCheck geometryD6Chunk148 priceD6Chunk148_scores priceD6Chunk148 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk148) 146932807680000000000000 11236139917020) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk148_checked : compactChargeCheck geometryD6Chunk148 priceD6Chunk148 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk148_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk148_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk148) 146932807680000000000000 11236139917020 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk148_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk150 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2081051175065742040000000⟩, ⟨0, 2081050812676735060000000⟩)
  | .score2 => (⟨0, 1453432124076300061572328⟩, ⟨0, 1453431870979292901138892⟩)
  | .score3 => (⟨1337818349848603786046642, 0⟩, ⟨1337818582812960239060828, 0⟩)
  | .score4 => (⟨1453431841249995577185534, 0⟩, ⟨1453432094346997560633156, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1453431870979292901138892, 0⟩, ⟨1453432124076300061572328, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨29729297323953358, 0⟩, ⟨29729302500939172, 0⟩)
  | .rough => (⟨297292973239533580000000, 0⟩, ⟨297293025009391720000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk150_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk133 compactSamplesD6Chunk133_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk150_ledger : (compactLinkedCheck geometryD6Chunk150 priceD6Chunk150_scores priceD6Chunk150 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk150) 146932807680000000000000 4274770046580) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk150_checked : compactChargeCheck geometryD6Chunk150 priceD6Chunk150 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk150_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk150_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk150) 146932807680000000000000 4274770046580 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk150_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk153 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1591079899663609800000000⟩, ⟨0, 1591078963076951400000000⟩)
  | .score2 => (⟨0, 1037148063181158158631536⟩, ⟨0, 1037147452665596390649648⟩)
  | .score3 => (⟨848575425759987905640648, 0⟩, ⟨848575925272859897818536, 0⟩)
  | .score4 => (⟨1037147431451210216290296, 0⟩, ⟨1037148041966759496450072, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1037147452665596390649648, 0⟩, ⟨1037148063181158158631536, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨21214386174359352, 0⟩, ⟨21214398662181464, 0⟩)
  | .rough => (⟨212143861743593520000000, 0⟩, ⟨212143986621814640000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk153_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk135 compactSamplesD6Chunk135_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk153_ledger : (compactLinkedCheck geometryD6Chunk153 priceD6Chunk153_scores priceD6Chunk153 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk153) 146932807680000000000000 3073892068800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk153_checked : compactChargeCheck geometryD6Chunk153 priceD6Chunk153 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk153_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk153_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk153) 146932807680000000000000 3073892068800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk153_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk161 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 796867790001883560000000⟩, ⟨0, 796867322535410880000000⟩)
  | .score2 => (⟨0, 619785864100449657317352⟩, ⟨0, 619785500515529620232896⟩)
  | .score3 => (⟨398433661267705440000000, 0⟩, ⟨398433895000941780000000, 0⟩)
  | .score4 => (⟨708326291995371869804816, 0⟩, ⟨708326707520998108376142, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨619785500515529620232896, 0⟩, ⟨619785864100449657317352, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨132811220422568480000000, 0⟩, ⟨132811298333647260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk161_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk143 compactSamplesD6Chunk143_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk161_ledger : (compactLinkedCheck geometryD6Chunk161 priceD6Chunk161_scores priceD6Chunk161 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk161) 146932807680000000000000 1881455986260) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk161_checked : compactChargeCheck geometryD6Chunk161 priceD6Chunk161 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk161_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk161_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk161) 146932807680000000000000 1881455986260 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk161_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk171 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 7607791783641905240000000⟩, ⟨0, 7607784891703607240000000⟩)
  | .score2 => (⟨0, 4830342419752111464368760⟩, ⟨0, 4830338043919693610366760⟩)
  | .score3 => (⟨2173652717518389329948468, 0⟩, ⟨2173654686643518873687068, 0⟩)
  | .score4 => (⟨5285338682542713519445484, 0⟩, ⟨5285343470562958918377284, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4830338043919693610366760, 0⟩, ⟨4830342419752111464368760, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1086826413100515320000000, 0⟩, ⟨1086827397663129320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk171_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk151 compactSamplesD6Chunk151_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk171_ledger : (compactLinkedCheck geometryD6Chunk171 priceD6Chunk171_scores priceD6Chunk171 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk171) 146932807680000000000000 15041552963400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk171_checked : compactChargeCheck geometryD6Chunk171 priceD6Chunk171 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk171_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk171_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk171) 146932807680000000000000 15041552963400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk171_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk173 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2320726263213439760000000⟩, ⟨0, 2320723718821550560000000⟩)
  | .score2 => (⟨0, 1547150355894885642898336⟩, ⟨0, 1547148659634159286913216⟩)
  | .score3 => (⟨773574561889451525611664, 0⟩, ⟨773575410020069142793144, 0⟩)
  | .score4 => (⟨1694496149449165124563760, 0⟩, ⟨1694498007258530355001960, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1547148659634159286913216, 0⟩, ⟨1547150355894885642898336, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨331531959831650080000000, 0⟩, ⟨331532323316205680000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk173_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk152 compactSamplesD6Chunk152_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk173_ledger : (compactLinkedCheck geometryD6Chunk173 priceD6Chunk173_scores priceD6Chunk173 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk173) 146932807680000000000000 4763888205840) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk173_checked : compactChargeCheck geometryD6Chunk173 priceD6Chunk173 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk173_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk173_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk173) 146932807680000000000000 4763888205840 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk173_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk174 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3031170343001494540000000⟩, ⟨0, 3031167340346594260000000⟩)
  | .score2 => (⟨0, 2020779593565305445401144⟩, ⟨0, 2020777591796001053094536⟩)
  | .score3 => (⟨866047811527598360000000, 0⟩, ⟨866048669428998440000000, 0⟩)
  | .score4 => (⟨2309460123467882879128006, 0⟩, ⟨2309462411204249139651274, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2020777591796001053094536, 0⟩, ⟨2020779593565305445401144, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨433023905763799180000000, 0⟩, ⟨433024334714499220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk174_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk153 compactSamplesD6Chunk153_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk174_ledger : (compactLinkedCheck geometryD6Chunk174 priceD6Chunk174_scores priceD6Chunk174 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk174) 146932807680000000000000 6168281318730) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk174_checked : compactChargeCheck geometryD6Chunk174 priceD6Chunk174 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk174_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk174_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk174) 146932807680000000000000 6168281318730 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk174_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk175 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5246366963197146920000000⟩, ⟨0, 5246364530200070760000000⟩)
  | .score2 => (⟨0, 3497576876225972324407312⟩, ⟨0, 3497575254228431321889936⟩)
  | .score3 => (⟨1998615009158460001904088, 0⟩, ⟨1998615936014465843836696, 0⟩)
  | .score4 => (⟨3664126417552227485380764, 0⟩, ⟨3664128116787728424774588, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3497575254228431321889936, 0⟩, ⟨3497576876225972324407312, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨749480647171438680000000, 0⟩, ⟨749480994742449560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk175_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk153 compactSamplesD6Chunk153_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk175_ledger : (compactLinkedCheck geometryD6Chunk175 priceD6Chunk175_scores priceD6Chunk175 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk175) 146932807680000000000000 10733112813600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk175_checked : compactChargeCheck geometryD6Chunk175 priceD6Chunk175 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk175_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk175_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk175) 146932807680000000000000 10733112813600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk175_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk176 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 8082226491127444880000000⟩, ⟨0, 8082220819657340020000000⟩)
  | .score2 => (⟨0, 5388149300666079398059168⟩, ⟨0, 5388145519687197799414472⟩)
  | .score3 => (⟨3463808807249991156323714, 0⟩, ⟨3463811237879955075322216, 0⟩)
  | .score4 => (⟨5388145404226900375738186, 0⟩, ⟨5388149185205700953381384, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5388145519687197799414472, 0⟩, ⟨5388149300666079398059168, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨115460297423676286, 0⟩, ⟨115460378444677784, 0⟩)
  | .rough => (⟨1154602974236762860000000, 0⟩, ⟨1154603784446777840000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk176_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk154 compactSamplesD6Chunk154_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk176_ledger : (compactLinkedCheck geometryD6Chunk176 priceD6Chunk176_scores priceD6Chunk176 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk176) 146932807680000000000000 16336595700900) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk176_checked : compactChargeCheck geometryD6Chunk176 priceD6Chunk176 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk176_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk176_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk176) 146932807680000000000000 16336595700900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk176_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk182 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 12084485762819416640000000⟩, ⟨0, 12084482675751531200000000⟩)
  | .score2 => (⟨0, 7049281146155603189773616⟩, ⟨0, 7049279345366569312219280⟩)
  | .score3 => (⟨2014080395606577384368620, 0⟩, ⟨2014080910117878761585764, 0⟩)
  | .score4 => (⟨7720639275827383844483300, 0⟩, ⟨7720641248120133396645260, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨7049279345366569312219280, 0⟩, ⟨7049281146155603189773616, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1510560334468941400000000, 0⟩, ⟨1510560720352427080000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk182_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk157 compactSamplesD6Chunk157_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk182_ledger : (compactLinkedCheck geometryD6Chunk182 priceD6Chunk182_scores priceD6Chunk182 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk182) 146932807680000000000000 21828332885040) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk182_checked : compactChargeCheck geometryD6Chunk182 priceD6Chunk182 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk182_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk182_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk182) 146932807680000000000000 21828332885040 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk182_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk184 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 8381477803678073760000000⟩, ⟨0, 8381471458044003840000000⟩)
  | .score2 => (⟨0, 4889193848874612352353144⟩, ⟨0, 4889190147255901598599296⟩)
  | .score3 => (⟨1746139817246905316299968, 0⟩, ⟨1746141139253950336016052, 0⟩)
  | .score4 => (⟨5122008670817976651815904, 0⟩, ⟨5122012548704203511715906, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4889190147255901598599296, 0⟩, ⟨4889193848874612352353144, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1047683932255500480000000, 0⟩, ⟨1047684725459759220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk184_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk158 compactSamplesD6Chunk158_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk184_ledger : (compactLinkedCheck geometryD6Chunk184 priceD6Chunk184_scores priceD6Chunk184 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk184) 146932807680000000000000 15013220347080) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk184_checked : compactChargeCheck geometryD6Chunk184 priceD6Chunk184 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk184_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk184_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk184) 146932807680000000000000 15013220347080 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk184_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk185 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 10225813780962382560000000⟩, ⟨0, 10225808414515549760000000⟩)
  | .score2 => (⟨0, 5965056164162196650229864⟩, ⟨0, 5965053033735861365482544⟩)
  | .score3 => (⟨2556451975806282258555628, 0⟩, ⟨2556453317417923377970218, 0⟩)
  | .score4 => (⟨5965052905913256184038172, 0⟩, ⟨5965056036339524388200082, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5965053033735861365482544, 0⟩, ⟨5965056164162196650229864, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨127822605181444372, 0⟩, ⟨127822672262029782, 0⟩)
  | .rough => (⟨1278226051814443720000000, 0⟩, ⟨1278226722620297820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk185_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk159 compactSamplesD6Chunk159_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk185_ledger : (compactLinkedCheck geometryD6Chunk185 priceD6Chunk185_scores priceD6Chunk185 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk185) 146932807680000000000000 18157938284160) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk185_checked : compactChargeCheck geometryD6Chunk185 priceD6Chunk185 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk185_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk185_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk185) 146932807680000000000000 18157938284160 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk185_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk187 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3679315396098491680000000⟩, ⟨0, 3679315029956297280000000⟩)
  | .score2 => (⟨0, 2248469835076490641669604⟩, ⟨0, 2248469611322995540355784⟩)
  | .score3 => (⟨1303090724445709328515428, 0⟩, ⟨1303090854121068319589618, 0⟩)
  | .score4 => (⟨2452875935444046237255972, 0⟩, ⟨2452876179538767749891282, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2248469611322995540355784, 0⟩, ⟨2248469835076490641669604, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨459914378744537160000000, 0⟩, ⟨459914424512311460000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk187_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk160 compactSamplesD6Chunk160_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk187_ledger : (compactLinkedCheck geometryD6Chunk187 priceD6Chunk187_scores priceD6Chunk187 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk187) 146932807680000000000000 6816783400560) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk187_checked : compactChargeCheck geometryD6Chunk187 priceD6Chunk187 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk187_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk187_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk187) 146932807680000000000000 6816783400560 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk187_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk189 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2269598178928773440000000⟩, ⟨0, 2269597589877405920000000⟩)
  | .score2 => (⟨0, 1386976242503478246033832⟩, ⟨0, 1386975882527752168371676⟩)
  | .score3 => (⟨898382360413159927688284, 0⟩, ⟨898382593579321328926888, 0⟩)
  | .score4 => (⟨1450020225349939154133530, 0⟩, ⟨1450020601688194219066460, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1386975882527752168371676, 0⟩, ⟨1386976242503478246033832, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨283699698734675740000000, 0⟩, ⟨283699772366096680000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk189_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk161 compactSamplesD6Chunk161_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk189_ledger : (compactLinkedCheck geometryD6Chunk189 priceD6Chunk189_scores priceD6Chunk189 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk189) 146932807680000000000000 4192800315120) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk189_checked : compactChargeCheck geometryD6Chunk189 priceD6Chunk189 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk189_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk189_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk189) 146932807680000000000000 4192800315120 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk189_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk190 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 6615350503886475200000000⟩, ⟨0, 6615346311545594240000000⟩)
  | .score2 => (⟨0, 4042712965629279954461560⟩, ⟨0, 4042710403643966275681072⟩)
  | .score3 => (⟨2894213928609368585680072, 0⟩, ⟨2894215762758451601419060, 0⟩)
  | .score4 => (⟨4042710320952137381361144, 0⟩, ⟨4042712882937398655880620, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4042710403643966275681072, 0⟩, ⟨4042712965629279954461560, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨82691828894319928, 0⟩, ⟨82691881298580940, 0⟩)
  | .rough => (⟨826918288943199280000000, 0⟩, ⟨826918812985809400000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk190_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk161 compactSamplesD6Chunk161_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk190_ledger : (compactLinkedCheck geometryD6Chunk190 priceD6Chunk190_scores priceD6Chunk190 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk190) 146932807680000000000000 12131956230840) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk190_checked : compactChargeCheck geometryD6Chunk190 priceD6Chunk190 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk190_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk190_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk190) 146932807680000000000000 12131956230840 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk190_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk192 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2103650493522396510000000⟩, ⟨0, 2103650010234979650000000⟩)
  | .score2 => (⟨0, 1209942399033579519475644⟩, ⟨0, 1209942121064430947075460⟩)
  | .score3 => (⟨577472543579602216725570, 0⟩, ⟨577472676246734361480798, 0⟩)
  | .score4 => (⟨1319936857093122519552930, 0⟩, ⟨1319937160332193172559102, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1209942121064430947075460, 0⟩, ⟨1209942399033579519475644, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨247488236498232900000000, 0⟩, ⟨247488293355576060000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk192_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk162 compactSamplesD6Chunk162_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk192_ledger : (compactLinkedCheck geometryD6Chunk192 priceD6Chunk192_scores priceD6Chunk192 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk192) 146932807680000000000000 3682723968000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk192_checked : compactChargeCheck geometryD6Chunk192 priceD6Chunk192 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk192_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk192_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk192) 146932807680000000000000 3682723968000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk192_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk194 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2606820700509283470000000⟩, ⟨0, 2606820249289874240000000⟩)
  | .score2 => (⟨0, 1499347397268118769354268⟩, ⟨0, 1499347137743308837590656⟩)
  | .score3 => (⟨920054174963246798942656, 0⟩, ⟨920054334217150630479018, 0⟩)
  | .score4 => (⟨1499347107074835316533312, 0⟩, ⟨1499347366599639939833286, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1499347137743308837590656, 0⟩, ⟨1499347397268118769354268, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨30668473521057344, 0⟩, ⟨30668478829520982, 0⟩)
  | .rough => (⟨306684735210573440000000, 0⟩, ⟨306684788295209820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk194_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk163 compactSamplesD6Chunk163_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk194_ledger : (compactLinkedCheck geometryD6Chunk194 priceD6Chunk194_scores priceD6Chunk194 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk194) 146932807680000000000000 4545463910400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk194_checked : compactChargeCheck geometryD6Chunk194 priceD6Chunk194 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk194_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk194_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk194) 146932807680000000000000 4545463910400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk194_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk195 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 10337537473685691660000000⟩, ⟨0, 10337535009569757060000000⟩)
  | .score2 => (⟨0, 5360202931349437000850248⟩, ⟨0, 5360201653660094693817368⟩)
  | .score3 => (⟨382871628733935411223122, 0⟩, ⟨382871719997479418201142, 0⟩)
  | .score4 => (⟨5870697043777175135784230, 0⟩, ⟨5870698443151215406388530, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5360201653660094693817368, 0⟩, ⟨5360202931349437000850248, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1148615001063306340000000, 0⟩, ⟨1148615274853965740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk195_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk164 compactSamplesD6Chunk164_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk195_ledger : (compactLinkedCheck geometryD6Chunk195 priceD6Chunk195_scores priceD6Chunk195 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk195) 146932807680000000000000 16631321246820) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk195_checked : compactChargeCheck geometryD6Chunk195 priceD6Chunk195 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk195_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk195_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk195) 146932807680000000000000 16631321246820 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk195_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk197 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 8284559457054589380000000⟩, ⟨0, 8284554241756346340000000⟩)
  | .score2 => (⟨0, 4295696146174171862215064⟩, ⟨0, 4295693441946303149336152⟩)
  | .score3 => (⟨613670623207475715878916, 0⟩, ⟨613671009525825457373412, 0⟩)
  | .score4 => (⟨4500250224298192368447498, 0⟩, ⟨4500253057298786380732986, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4295693441946303149336152, 0⟩, ⟨4295696146174171862215064, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨920506026861816260000000, 0⟩, ⟨920506606339398820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk197_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk165 compactSamplesD6Chunk165_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk197_ledger : (compactLinkedCheck geometryD6Chunk197 priceD6Chunk197_scores priceD6Chunk197 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk197) 146932807680000000000000 13188487653810) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk197_checked : compactChargeCheck geometryD6Chunk197 priceD6Chunk197 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk197_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk197_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk197) 146932807680000000000000 13188487653810 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk197_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk199 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5352115664285782740000000⟩, ⟨0, 5352114804615102600000000⟩)
  | .score2 => (⟨0, 2907321203829932581858164⟩, ⟨0, 2907320736848470772316360⟩)
  | .score3 => (⟨1090245588524873475499620, 0⟩, ⟨1090245763642971801534138, 0⟩)
  | .score4 => (⟨3171622616610336999481380, 0⟩, ⟨3171623126044658105172762, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2907320736848470772316360, 0⟩, ⟨2907321203829932581858164, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨594679422735011400000000, 0⟩, ⟨594679518253975860000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk199_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk166 compactSamplesD6Chunk166_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk199_ledger : (compactLinkedCheck geometryD6Chunk199 priceD6Chunk199_scores priceD6Chunk199 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk199) 146932807680000000000000 8901050450580) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk199_checked : compactChargeCheck geometryD6Chunk199 priceD6Chunk199 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk199_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk199_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk199) 146932807680000000000000 8901050450580 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk199_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk196 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 44865310767349698180000000⟩, ⟨0, 44865289835641019340000000⟩)
  | .score2 => (⟨0, 23263487160575125858567704⟩, ⟨0, 23263476307099962738500552⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨26586830278901337585148342, 0⟩, ⟨26586842682873052254314034, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨23263476307099962738500552, 0⟩, ⟨23263487160575125858567704, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4985032203960113260000000, 0⟩, ⟨4985034529705522020000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk196_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk164 compactSamplesD6Chunk164_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk196_ledger : (compactLinkedCheck geometryD6Chunk196 priceD6Chunk196_scores priceD6Chunk196 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk196) 146932807680000000000000 71683729201200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk196_checked : compactChargeCheck geometryD6Chunk196 priceD6Chunk196 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk196_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk196_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk196) 146932807680000000000000 71683729201200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk196_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk200 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9383871434910356700000000⟩, ⟨0, 9383867163101136960000000⟩)
  | .score2 => (⟨0, 5097410091261462555570620⟩, ⟨0, 5097407770773210378824256⟩)
  | .score3 => (⟨1563977860516856160000000, 0⟩, ⟨1563978572485059450000000, 0⟩)
  | .score4 => (⟨5792508868338717503618016, 0⟩, ⟨5792511505257203146119570, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5097407770773210378824256, 0⟩, ⟨5097410091261462555570620, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1042651907011237440000000, 0⟩, ⟨1042652381656706300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk200_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk166 compactSamplesD6Chunk166_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk200_ledger : (compactLinkedCheck geometryD6Chunk200 priceD6Chunk200_scores priceD6Chunk200 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk200) 146932807680000000000000 15683584225200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk200_checked : compactChargeCheck geometryD6Chunk200 priceD6Chunk200 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk200_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk200_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk200) 146932807680000000000000 15683584225200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk200_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk202 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 6565181083236981720000000⟩, ⟨0, 6565176753371949240000000⟩)
  | .score2 => (⟨0, 3566270119617292349437592⟩, ⟨0, 3566267767592558905875064⟩)
  | .score3 => (⟨1823660136323577529200564, 0⟩, ⟨1823661339063816219589092, 0⟩)
  | .score4 => (⟨3566267694646150535075628, 0⟩, ⟨3566270046670835869026684, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3566267767592558905875064, 0⟩, ⟨3566270119617292349437592, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨72946408370799436, 0⟩, ⟨72946456480410908, 0⟩)
  | .rough => (⟨729464083707994360000000, 0⟩, ⟨729464564804109080000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk202_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk167 compactSamplesD6Chunk167_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk202_ledger : (compactLinkedCheck geometryD6Chunk202 priceD6Chunk202_scores priceD6Chunk202 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk202) 146932807680000000000000 10843104325980) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk202_checked : compactChargeCheck geometryD6Chunk202 priceD6Chunk202 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk202_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk202_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk202) 146932807680000000000000 10843104325980 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk202_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk201 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3744839579199402780000000⟩, ⟨0, 3744838686575106540000000⟩)
  | .score2 => (⟨0, 2034233225974362482074108⟩, ⟨0, 2034232741092176390784844⟩)
  | .score3 => (⟨901535211621127970184396, 0⟩, ⟨901535426512155638152572, 0⟩)
  | .score4 => (⟨2126697842991283277789570, 0⟩, ⟨2126698349913563327020490, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2034232741092176390784844, 0⟩, ⟨2034233225974362482074108, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨416093187397234060000000, 0⟩, ⟨416093286577711420000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk201_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk167 compactSamplesD6Chunk167_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk201_ledger : (compactLinkedCheck geometryD6Chunk201 priceD6Chunk201_scores priceD6Chunk201 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk201) 146932807680000000000000 6215564926890) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk201_checked : compactChargeCheck geometryD6Chunk201 priceD6Chunk201 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk201_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk201_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk201) 146932807680000000000000 6215564926890 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk201_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk204 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3021081298612725810000000⟩, ⟨0, 3021080709221210670000000⟩)
  | .score2 => (⟨0, 1554708031069830809701452⟩, ⟨0, 1554707727757330595506164⟩)
  | .score3 => (⟨424011317009711289750138, 0⟩, ⟨424011399731325381709734, 0⟩)
  | .score4 => (⟨1696044791026101597756762, 0⟩, ⟨1696045121912464903776966, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1554707727757330595506164, 0⟩, ⟨1554708031069830809701452, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨318008495707495860000000, 0⟩, ⟨318008557748707980000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk204_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk168 compactSamplesD6Chunk168_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk204_ledger : (compactLinkedCheck geometryD6Chunk204 priceD6Chunk204_scores priceD6Chunk204 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk204) 146932807680000000000000 4807445428800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk204_checked : compactChargeCheck geometryD6Chunk204 priceD6Chunk204 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk204_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk204_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk204) 146932807680000000000000 4807445428800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk204_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk205 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1293323490890264900000000⟩, ⟨0, 1293323099264945610000000⟩)
  | .score2 => (⟨0, 665569780919729563397080⟩, ⟨0, 665569579381614932043612⟩)
  | .score3 => (⟨136139273606836380000000, 0⟩, ⟨136139314830554200000000, 0⟩)
  | .score4 => (⟨756329072429626917570882, 0⟩, ⟨756329301450213224971380, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨665569579381614932043612, 0⟩, ⟨665569780919729563397080, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨136139273606836380000000, 0⟩, ⟨136139314830554200000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk205_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk169 compactSamplesD6Chunk169_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk205_ledger : (compactLinkedCheck geometryD6Chunk205 priceD6Chunk205_scores priceD6Chunk205 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk205) 146932807680000000000000 2074867250400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk205_checked : compactChargeCheck geometryD6Chunk205 priceD6Chunk205 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk205_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk205_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk205) 146932807680000000000000 2074867250400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk205_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk234 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2879490169600560980000000⟩, ⟨0, 2879489590469957450000000⟩)
  | .score2 => (⟨0, 1204492160750821989975896⟩, ⟨0, 1204491918500204374725740⟩)
  | .score3 => (⟨1185672116558462703648060, 0⟩, ⟨1185672355023991707045624, 0⟩)
  | .score4 => (⟨1355053687792601937768210, 0⟩, ⟨1355053960324602964659684, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1204491918500204374725740, 0⟩, ⟨1204492160750821989975896, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨338763481231759700000000, 0⟩, ⟨338763549364771880000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk234_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk201 compactSamplesD6Chunk201_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk234_ledger : (compactLinkedCheck geometryD6Chunk234 priceD6Chunk234_scores priceD6Chunk234 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk234) 146932807680000000000000 4989739692600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk234_checked : compactChargeCheck geometryD6Chunk234 priceD6Chunk234 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk234_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk234_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk234) 146932807680000000000000 4989739692600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk234_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk235 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4294669861719599270000000⟩, ⟨0, 4294668827135640290000000⟩)
  | .score2 => (⟨0, 1796462525229475341972404⟩, ⟨0, 1796462092462494094446908⟩)
  | .score3 => (⟨1768392945416585363279052, 0⟩, ⟨1768393371421720600127076, 0⟩)
  | .score4 => (⟨1835760080623831670716998, 0⟩, ⟨1835760522857682148069074, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1796462092462494094446908, 0⟩, ⟨1796462525229475341972404, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨505255156133604740000000, 0⟩, ⟨505255277849364620000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk235_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk202 compactSamplesD6Chunk202_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk235_ledger : (compactLinkedCheck geometryD6Chunk235 priceD6Chunk235_scores priceD6Chunk235 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk235) 146932807680000000000000 7375753647000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk235_checked : compactChargeCheck geometryD6Chunk235 priceD6Chunk235 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk235_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk235_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk235) 146932807680000000000000 7375753647000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk235_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk249 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9454439560780849680000000⟩, ⟨0, 9454433889303948420000000⟩)
  | .score2 => (⟨0, 3735085809886722817699184⟩, ⟨0, 3735083569304109875701596⟩)
  | .score3 => (⟨3151477753002785266578924, 0⟩, ⟨3151479643494959653758896, 0⟩)
  | .score4 => (⟨4201969882123563463026234, 0⟩, ⟨4201972402779522908156136, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3735083569304109875701596, 0⟩, ⟨3735085809886722817699184, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1050492654367105380000000, 0⟩, ⟨1050493284531205520000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk249_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk215 compactSamplesD6Chunk215_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk249_ledger : (compactLinkedCheck geometryD6Chunk249 priceD6Chunk249_scores priceD6Chunk249 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk249) 146932807680000000000000 15711540803550) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk249_checked : compactChargeCheck geometryD6Chunk249 priceD6Chunk249 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk249_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk249_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk249) 146932807680000000000000 15711540803550 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk249_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk250 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 7147036600586649360000000⟩, ⟨0, 7147031323400826480000000⟩)
  | .score2 => (⟨0, 2823519555863287066208368⟩, ⟨0, 2823517471049929652715024⟩)
  | .score3 => (⟨2382343615644023862203856, 0⟩, ⟨2382345374705847551407792, 0⟩)
  | .score4 => (⟨3176457810075708837713496, 0⟩, ⟨3176460155491219669927272, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2823517471049929652715024, 0⟩, ⟨2823519555863287066208368, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨794114591488980720000000, 0⟩, ⟨794115177842961040000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk250_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk216 compactSamplesD6Chunk216_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk250_ledger : (compactLinkedCheck geometryD6Chunk250 priceD6Chunk250_scores priceD6Chunk250 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk250) 146932807680000000000000 11840572726200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk250_checked : compactChargeCheck geometryD6Chunk250 priceD6Chunk250 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk250_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk250_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk250) 146932807680000000000000 11840572726200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk250_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk251 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 11156673065997862260000000⟩, ⟨0, 11156663940385927680000000⟩)
  | .score2 => (⟨0, 4407572864203952927729388⟩, ⟨0, 4407569259025303864835584⟩)
  | .score3 => (⟨3718887732202777218090496, 0⟩, ⟨3718890774073219286714172, 0⟩)
  | .score4 => (⟨4958516439097661383316736, 0⟩, ⟨4958520494924478093499602, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4407569259025303864835584, 0⟩, ⟨4407572864203952927729388, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1239629326709547520000000, 0⟩, ⟨1239630340666429140000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk251_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk216 compactSamplesD6Chunk216_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk251_ledger : (compactLinkedCheck geometryD6Chunk251 priceD6Chunk251_scores priceD6Chunk251 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk251) 146932807680000000000000 18409619428200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk251_checked : compactChargeCheck geometryD6Chunk251 priceD6Chunk251 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk251_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk251_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk251) 146932807680000000000000 18409619428200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk251_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk260 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3732911083917254020000000⟩, ⟨0, 3732909679824308340000000⟩)
  | .score2 => (⟨0, 1397112387647215261397672⟩, ⟨0, 1397111862138944713724424⟩)
  | .score3 => (⟨982344573997772093172456, 0⟩, ⟨982344943495886133320968, 0⟩)
  | .score4 => (⟨1571751169080048156103596, 0⟩, ⟨1571751760276974456623388, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1397111862138944713724424, 0⟩, ⟨1397112387647215261397672, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨392937861034137720000000, 0⟩, ⟨392938008833395160000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk260_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk222 compactSamplesD6Chunk222_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk260_ledger : (compactLinkedCheck geometryD6Chunk260 priceD6Chunk260_scores priceD6Chunk260 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk260) 146932807680000000000000 5939429282100) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk260_checked : compactChargeCheck geometryD6Chunk260 priceD6Chunk260 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk260_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk260_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk260) 146932807680000000000000 5939429282100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk260_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk261 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 15010950594435463950000000⟩, ⟨0, 15010937319363736980000000⟩)
  | .score2 => (⟨0, 5618131413898685313302220⟩, ⟨0, 5618126445452681720729928⟩)
  | .score3 => (⟨3950246346970724060763432, 0⟩, ⟨3950249840410372735569180, 0⟩)
  | .score4 => (⟨6320393554715665722672012, 0⟩, ⟨6320399144218572599492130, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5618126445452681720729928, 0⟩, ⟨5618131413898685313302220, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1580098665196182840000000, 0⟩, ⟨1580100062572154100000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk261_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk222 compactSamplesD6Chunk222_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk261_ledger : (compactLinkedCheck geometryD6Chunk261 priceD6Chunk261_scores priceD6Chunk261 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk261) 146932807680000000000000 23813430956100) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk261_checked : compactChargeCheck geometryD6Chunk261 priceD6Chunk261 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk261_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk261_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk261) 146932807680000000000000 23813430956100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk261_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk267 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4760804641291753400000000⟩, ⟨0, 4760800587992107800000000⟩)
  | .score2 => (⟨0, 1692729893772438722673428⟩, ⟨0, 1692728452599780845514276⟩)
  | .score3 => (⟨952160022382409800157844, 0⟩, ⟨952160833042257854164932, 0⟩)
  | .score4 => (⟨1904319901940801960552454, 0⟩, ⟨1904321523260376469577262, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1692728452599780845514276, 0⟩, ⟨1692729893772438722673428, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨476080058799210780000000, 0⟩, ⟨476080464129175340000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk267_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk225 compactSamplesD6Chunk225_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk267_ledger : (compactLinkedCheck geometryD6Chunk267 priceD6Chunk267_scores priceD6Chunk267 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk267) 146932807680000000000000 7274702488500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk267_checked : compactChargeCheck geometryD6Chunk267 priceD6Chunk267 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk267_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk267_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk267) 146932807680000000000000 7274702488500 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk267_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk268 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2521784094654389600000000⟩, ⟨0, 2521782561849911800000000⟩)
  | .score2 => (⟨0, 896634002924161249071632⟩, ⟨0, 896633457927221367011956⟩)
  | .score3 => (⟨504356461934331123001764, 0⟩, ⟨504356768495196026912208, 0⟩)
  | .score4 => (⟨1008712848215185390506174, 0⟩, ⟨1008713461336869214192728, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨896633457927221367011956, 0⟩, ⟨896634002924161249071632, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨252178256184991180000000, 0⟩, ⟨252178409465438960000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk268_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk226 compactSamplesD6Chunk226_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk268_ledger : (compactLinkedCheck geometryD6Chunk268 priceD6Chunk268_scores priceD6Chunk268 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk268) 146932807680000000000000 3856217016600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk268_checked : compactChargeCheck geometryD6Chunk268 priceD6Chunk268 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk268_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk268_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk268) 146932807680000000000000 3856217016600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk268_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk266 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2569684725879390000000000⟩, ⟨0, 2569682029277329400000000⟩)
  | .score2 => (⟨0, 913665331977631380793800⟩, ⟨0, 913664373186153151295348⟩)
  | .score3 => (⟨513936354461825294453412, 0⟩, ⟨513936893782183482412200, 0⟩)
  | .score4 => (⟨1027872631833189710586942, 0⟩, ⟨1027873710473825188442700, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨913664373186153151295348, 0⟩, ⟨913665331977631380793800, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨256968202927732940000000, 0⟩, ⟨256968472587939000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk266_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk225 compactSamplesD6Chunk225_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk266_ledger : (compactLinkedCheck geometryD6Chunk266 priceD6Chunk266_scores priceD6Chunk266 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk266) 146932807680000000000000 3920026599450) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk266_checked : compactChargeCheck geometryD6Chunk266 priceD6Chunk266 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk266_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk266_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk266) 146932807680000000000000 3920026599450 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk266_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk269 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 10081456881339718800000000⟩, ⟨0, 10081450503836820600000000⟩)
  | .score2 => (⟨0, 3584516635656633880615896⟩, ⟨0, 3584514368100912359897652⟩)
  | .score3 => (⟨2016289899138354043263588, 0⟩, ⟨2016291174638806133205624, 0⟩)
  | .score4 => (⟨4032579495833192971422558, 0⟩, ⟨4032582046833905826219684, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3584514368100912359897652, 0⟩, ⟨3584516635656633880615896, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1008145050383682060000000, 0⟩, ⟨1008145688133971880000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk269_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk226 compactSamplesD6Chunk226_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk269_ledger : (compactLinkedCheck geometryD6Chunk269 priceD6Chunk269_scores priceD6Chunk269 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk269) 146932807680000000000000 15320514401100) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk269_checked : compactChargeCheck geometryD6Chunk269 priceD6Chunk269 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk269_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk269_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk269) 146932807680000000000000 15320514401100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk269_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk279 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1373039956566172400000000⟩, ⟨0, 1373038593534292400000000⟩)
  | .score2 => (⟨0, 305119822532043619690040⟩, ⟨0, 305119519636236879142040⟩)
  | .score3 => (⟨457679485410144348856920, 0⟩, ⟨457679939754058914460920, 0⟩)
  | .score4 => (⟨427167547176906596285640, 0⟩, ⟨427167971231254118153640, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨305119519636236879142040, 0⟩, ⟨305119822532043619690040, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨137303859353429240000000, 0⟩, ⟨137303995656617240000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk279_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk234 compactSamplesD6Chunk234_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk279_ledger : (compactLinkedCheck geometryD6Chunk279 priceD6Chunk279_scores priceD6Chunk279 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk279) 146932807680000000000000 2086825978350) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk279_checked : compactChargeCheck geometryD6Chunk279 priceD6Chunk279 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk279_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk279_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk279) 146932807680000000000000 2086825978350 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk279_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk280 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4765194925179533200000000⟩, ⟨0, 4765193936179440200000000⟩)
  | .score2 => (⟨0, 1058931623182738744723720⟩, ⟨0, 1058931403405061178068420⟩)
  | .score3 => (⟨1429558037898013974616794, 0⟩, ⟨1429558334598012204614004, 0⟩)
  | .score4 => (⟨1413674169298607684803732, 0⟩, ⟨1413674462701962014803112, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1058931403405061178068420, 0⟩, ⟨1058931623182738744723720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨476519393617944020000000, 0⟩, ⟨476519492517953320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk280_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk234 compactSamplesD6Chunk234_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk280_ledger : (compactLinkedCheck geometryD6Chunk280 priceD6Chunk280_scores priceD6Chunk280 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk280) 146932807680000000000000 7205543993250) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk280_checked : compactChargeCheck geometryD6Chunk280 priceD6Chunk280 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk280_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk280_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk280) 146932807680000000000000 7205543993250 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk280_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk283 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1653377801159139600000000⟩, ⟨0, 1653377151720892400000000⟩)
  | .score2 => (⟨0, 367417087066966436105160⟩, ⟨0, 367416942747435323002040⟩)
  | .score3 => (⟨551125662127725742636920, 0⟩, ⟨551125878607119828028680, 0⟩)
  | .score4 => (⟨514383984386753727545640, 0⟩, ⟨514384186434201196009560, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨367416942747435323002040, 0⟩, ⟨367417087066966436105160, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨165337715172089240000000, 0⟩, ⟨165337780115913960000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk283_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk236 compactSamplesD6Chunk236_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk283_ledger : (compactLinkedCheck geometryD6Chunk283 priceD6Chunk283_scores priceD6Chunk283 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk283) 146932807680000000000000 2524415309460) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk283_checked : compactChargeCheck geometryD6Chunk283 priceD6Chunk283 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk283_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk283_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk283) 146932807680000000000000 2524415309460 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk283_ledger).2

end Goldbach.DS6.Finite

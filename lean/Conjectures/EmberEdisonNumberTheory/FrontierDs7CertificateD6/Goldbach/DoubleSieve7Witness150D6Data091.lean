import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data044
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data045

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data091 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0537Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9312, 9810, 10806, 12780, 12812, 12880], 19⟩, [⟨![1576, 1576, 1576, 2016, 2028, 2028], 3⟩, ⟨![524, 524, 524, 676, 676, 676], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![524, 524, 524, 672, 672, 684], 1⟩, ⟨![524, 524, 524, 672, 676, 680], 1⟩, ⟨![1580, 1580, 1580, 2016, 2016, 2028], 3⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 4, 6], ![0, 1, 3, 6, 7, 8], ![0, 1, 3, 6, 9, 8], ![0, 1, 3, 4, 6, 9], ![0, 10, 1, 2, 3, 5], ![0, 10, 1, 2, 3, 7], ![0, 10, 1, 3, 7, 8], ![0, 10, 11, 2, 3, 5], ![0, 10, 11, 2, 3, 7], ![0, 10, 11, 12, 2, 7], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 7], ![0, 13, 2, 3, 4, 6], ![0, 13, 14, 2, 6, 7], ![0, 13, 14, 12, 2, 7], ![0, 13, 11, 2, 3, 5], ![0, 13, 11, 2, 3, 7], ![0, 13, 11, 12, 2, 7]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 50⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 114648⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 114648⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 14, 15], [6, 7, 8, 9, 10, 11, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨52, 0⟩, ⟨52, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨80376, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [1, 3, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 80172⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 149124⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 53⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 149124⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨80580, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨3348, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34272⟩⟩, [9, 12, 17], [10, 13, 14, 18]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨80580, 0⟩⟩, [9, 10, 17, 18], [11, 19]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨80376, 0⟩⟩, [12, 13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨0, 45900⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 49⟩], ⟨0, 3348⟩⟩, [15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [6, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [10, 11, 9, 9, 9, 9, 9, 9, 9, 9], [11, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 12, 12, 2, 2, 2], [13, 12, 12, 2, 2, 2], [12, 12, 2, 2, 2], [2, 14, 14, 14], [14, 14, 14], [10, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨2, by decide⟩],
    161390602950985728260057078055564191295727872552068569597849808075215892050923459467646371195965749810804810731583700992⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_misc : w150D6Packet0537Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_vertices01 : sliceAll w150D6Packet0537Packet.geometry.vertices (fastVertexTest w150D6Packet0537Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_vertices02 : sliceAll w150D6Packet0537Packet.geometry.vertices (fastVertexTest w150D6Packet0537Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_vertices03 : sliceAll w150D6Packet0537Packet.geometry.vertices (fastVertexTest w150D6Packet0537Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_vertices04 : sliceAll w150D6Packet0537Packet.geometry.vertices (fastVertexTest w150D6Packet0537Packet witness150Geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_vertices_all : sliceLedger w150D6Packet0537Packet.geometry.vertices (fastVertexTest w150D6Packet0537Packet witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0537_vertices01, w150D6Packet0537_vertices02, w150D6Packet0537_vertices03, w150D6Packet0537_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_vertices_all_standard : sliceLedger w150D6Packet0537Packet.geometry.vertices (w150D6Packet0537Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0537_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_planes01 : sliceAll w150D6Packet0537Packet.geometry.planes (fun G => G.check w150D6Packet0537Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_planes02 : sliceAll w150D6Packet0537Packet.geometry.planes (fun G => G.check w150D6Packet0537Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_planes03 : sliceAll w150D6Packet0537Packet.geometry.planes (fun G => G.check w150D6Packet0537Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_planes04 : sliceAll w150D6Packet0537Packet.geometry.planes (fun G => G.check w150D6Packet0537Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_planes05 : sliceAll w150D6Packet0537Packet.geometry.planes (fun G => G.check w150D6Packet0537Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_planes_all : sliceLedger w150D6Packet0537Packet.geometry.planes (fun G => G.check w150D6Packet0537Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0537_planes01, w150D6Packet0537_planes02, w150D6Packet0537_planes03, w150D6Packet0537_planes04, w150D6Packet0537_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_pairs01 : sliceAll (List.range w150D6Packet0537Packet.geometry.faces.length) w150D6Packet0537Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_pairs02 : sliceAll (List.range w150D6Packet0537Packet.geometry.faces.length) w150D6Packet0537Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_pairs03 : sliceAll (List.range w150D6Packet0537Packet.geometry.faces.length) w150D6Packet0537Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_pairs04 : sliceAll (List.range w150D6Packet0537Packet.geometry.faces.length) w150D6Packet0537Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_pairs05 : sliceAll (List.range w150D6Packet0537Packet.geometry.faces.length) w150D6Packet0537Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_pairs_all : sliceLedger (List.range w150D6Packet0537Packet.geometry.faces.length) w150D6Packet0537Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0537_pairs01, w150D6Packet0537_pairs02, w150D6Packet0537_pairs03, w150D6Packet0537_pairs04, w150D6Packet0537_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_volumes01 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_volumes02 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_volumes03 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_volumes04 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_volumes05 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_volumes06 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_volumes07 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_volumes_all : sliceLedger (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0537_volumes01, w150D6Packet0537_volumes02, w150D6Packet0537_volumes03, w150D6Packet0537_volumes04, w150D6Packet0537_volumes05, w150D6Packet0537_volumes06, w150D6Packet0537_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0537 : List (ChamberPacket 5) := [w150D6Packet0537Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_checked : w150D6Packet0537.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0537_misc w150D6Packet0537_vertices_all_standard w150D6Packet0537_planes_all w150D6Packet0537_pairs_all w150D6Packet0537_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0537_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0537) 32651735040000000000000 5723136000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0538 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6408, 7128, 8520, 9416, 9440, 9488], 14⟩, [⟨![456, 560, 560, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩, ⟨![456, 562, 562, 672, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 7, 2, 4, 6], ![0, 8, 2, 3, 4, 5], ![0, 8, 2, 4, 5, 6], ![0, 8, 2, 9, 10, 11], ![0, 8, 2, 9, 12, 11], ![0, 8, 2, 5, 9, 10], ![0, 8, 2, 5, 6, 10], ![0, 8, 2, 3, 9, 12], ![0, 8, 2, 3, 5, 9], ![0, 13, 7, 2, 4, 6], ![0, 13, 8, 2, 4, 6], ![0, 13, 8, 2, 10, 11], ![0, 13, 8, 2, 6, 10]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1116, 0⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], [2, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 25⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 29016⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨25, 0⟩, ⟨0, 25⟩], ⟨0, 1116⟩⟩, [0, 1, 2], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 50⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 92304⟩⟩, [3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [5, 7, 8], [6, 9, 10]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨149124, 0⟩⟩, [5, 6, 13], [7, 8, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [5, 6], [9, 10]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨147, 0⟩, ⟨151, 0⟩, ⟨149, 0⟩, ⟨0, 47⟩], ⟨258492, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨114648, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 59148⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 127692⟩⟩, [12], [13, 14]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [0, 4, 4, 4, 4, 4, 4, 1, 1, 1, 1], [4, 4, 4, 4, 4, 4, 1, 1, 1, 1], [5, 6, 6, 7, 7, 1, 1, 1, 1], [6, 6, 7, 7, 1, 1, 1, 1], [8, 5, 5, 1, 1, 1, 1], [5, 5, 1, 1, 1, 1], [9, 1, 1, 1, 1], [1, 1, 1, 1], [10, 10, 10], [11, 11], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨6, by decide⟩],
    161390602950985728260057078055564191295727872552068353918276470870097534714802763310600982098810369486224961902701707264⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0538_fast : w150D6Packet0538.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0538_checked : w150D6Packet0538.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0538_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0538_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0538) 32651735040000000000000 400896000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0539 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4122, 4134, 5928, 6052, 6068, 6096], 9⟩, [⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 7, 2, 3, 4], ![0, 8, 1, 2, 6, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨2232, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨2232, 0⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨10, by decide⟩],
    161390602950985728260057078055564191295727872552064903045103075588203817336871624797874756544324284292947380640589807616⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0539_fast : w150D6Packet0539.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0539_checked : w150D6Packet0539.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0539_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0539_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0539) 32651735040000000000000 3456000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0540 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7522, 7669, 7963, 10776, 10800, 12870], 16⟩, [⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 550, 676, 676, 786], 1⟩, ⟨![1462, 1462, 1462, 2028, 2028, 2358], 3⟩, ⟨![456, 503, 503, 676, 676, 786], 1⟩, ⟨![456, 505, 505, 672, 676, 786], 1⟩, ⟨![1466, 1466, 1466, 2016, 2028, 2358], 3⟩, ⟨![456, 456, 554, 672, 676, 786], 1⟩, ⟨![490, 490, 490, 672, 672, 786], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 456, 456, 676, 676, 880], 1⟩, ⟨![456, 456, 456, 672, 676, 884], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 6, 5], ![0, 10, 11, 7, 6, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 0⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 2736⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩], ⟨0, 28848⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩], ⟨28848, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩], ⟨0, 31584⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 2736⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 5], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨5, by decide⟩],
    161390602950985728260057078055564191295490730353310552769609001485578047882393734293958807730099046313899724917966897152⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0540_fast : w150D6Packet0540.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0540_checked : w150D6Packet0540.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0540_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0540_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0540) 32651735040000000000000 11303712000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0541Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10884, 11286, 12090, 15496, 15952, 17092], 23⟩, [⟨![456, 456, 456, 672, 780, 780], 1⟩, ⟨![524, 524, 524, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩, ⟨![524, 524, 524, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 672, 678, 678], 1⟩, ⟨![524, 524, 524, 672, 678, 678], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 456, 550, 676, 676, 786], 1⟩, ⟨![1466, 1466, 1466, 2016, 2028, 2358], 3⟩, ⟨![456, 505, 505, 672, 676, 786], 1⟩, ⟨![456, 456, 554, 672, 676, 786], 1⟩, ⟨![1462, 1462, 1462, 2028, 2028, 2358], 3⟩, ⟨![456, 503, 503, 676, 676, 786], 1⟩, ⟨![456, 456, 456, 676, 770, 786], 1⟩, ⟨![456, 456, 456, 672, 774, 786], 1⟩, ⟨![456, 456, 456, 676, 778, 778], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 6, 4], ![0, 1, 8, 2, 9, 3], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 8, 9, 3], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 12, 3, 4], ![0, 10, 11, 12, 13, 3], ![0, 10, 14, 1, 4, 5], ![0, 10, 14, 1, 8, 4], ![0, 10, 14, 15, 8, 4], ![0, 10, 14, 15, 12, 4], ![0, 10, 14, 11, 4, 5], ![0, 10, 14, 11, 12, 4], ![0, 16, 17, 11, 12, 13], ![0, 16, 10, 11, 12, 13], ![0, 16, 10, 14, 11, 12], ![0, 16, 10, 14, 15, 12], ![0, 18, 10, 1, 8, 9], ![0, 18, 10, 14, 1, 8], ![0, 18, 10, 14, 15, 8], ![0, 18, 16, 10, 14, 15]], [
      ⟨⟨![⟨52, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨150696, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨10968, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 75348⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 35⟩, ⟨0, 35⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 97248⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨32904, 0⟩⟩, [0, 1, 2, 3, 4, 5], [22, 23, 24, 25]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨50232, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨32904, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 273⟩, ⟨442, 0⟩, ⟨442, 0⟩, ⟨12155, 0⟩, ⟨867, 0⟩], ⟨9123036, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 715⟩, ⟨0, 51⟩], ⟨0, 555828⟩⟩, [6, 7, 8, 12, 13, 14], [9, 10, 11, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 1222⟩, ⟨208, 0⟩, ⟨0, 2652⟩, ⟨0, 0⟩, ⟨0, 2397⟩], ⟨0, 3541356⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 49⟩], ⟨0, 144300⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨1, 0⟩], ⟨18252, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [22, 23, 24, 25]⟩,
      ⟨⟨![⟨611, 0⟩, ⟨0, 104⟩, ⟨1326, 0⟩, ⟨36465, 0⟩, ⟨2601, 0⟩], ⟨27369108, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 5408⟩, ⟨0, 1274⟩, ⟨0, 1274⟩, ⟨0, 35035⟩, ⟨0, 2499⟩], ⟨0, 29120676⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨31584, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 2652⟩, ⟨0, 4030⟩, ⟨0, 1274⟩, ⟨0, 35035⟩, ⟨0, 2499⟩], ⟨0, 29120676⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨52, 0⟩, ⟨0, 0⟩, ⟨1326, 0⟩, ⟨51, 0⟩], ⟨930852, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 5512⟩, ⟨208, 0⟩, ⟨0, 2652⟩, ⟨0, 0⟩, ⟨0, 2397⟩], ⟨0, 5497596⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 28848⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 5408⟩, ⟨104, 0⟩, ⟨0, 2652⟩, ⟨0, 2652⟩, ⟨0, 2499⟩], ⟨0, 7359300⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨104, 0⟩, ⟨104, 0⟩, ⟨104, 0⟩, ⟨245, 0⟩, ⟨98, 0⟩], ⟨383352, 0⟩⟩, [18], [19, 20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩], ⟨7656, 0⟩⟩, [18, 19, 20, 21], [22, 23, 24, 25]⟩,
      ⟨⟨![⟨104, 0⟩, ⟨110, 0⟩, ⟨98, 0⟩, ⟨245, 0⟩, ⟨98, 0⟩], ⟨383352, 0⟩⟩, [19], [20, 21]⟩,
      ⟨⟨![⟨86, 0⟩, ⟨110, 0⟩, ⟨98, 0⟩, ⟨245, 0⟩, ⟨98, 0⟩], ⟨375144, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨8, 0⟩, ⟨0, 102⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 169200⟩⟩, [22], [23, 24]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 102⟩, ⟨0, 102⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 244440⟩⟩, [22, 23, 24], [25]⟩,
      ⟨⟨![⟨0, 212⟩, ⟨8, 0⟩, ⟨0, 102⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 244440⟩⟩, [23], [24]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [0, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11], [12, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11], [8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11], [13, 13, 14, 14, 14, 14, 14, 14, 10, 10, 10, 10, 11, 11, 11, 11], [15, 14, 14, 14, 14, 14, 14, 10, 10, 10, 10, 11, 11, 11, 11], [14, 14, 14, 14, 14, 14, 10, 10, 10, 10, 11, 11, 11, 11], [16, 17, 17, 8, 8, 10, 10, 10, 10, 11, 11, 11, 11], [17, 17, 8, 8, 10, 10, 10, 10, 11, 11, 11, 11], [8, 18, 18, 10, 10, 10, 10, 11, 11, 11, 11], [18, 18, 10, 10, 10, 10, 11, 11, 11, 11], [19, 10, 10, 10, 10, 11, 11, 11, 11], [10, 10, 10, 10, 11, 11, 11, 11], [20, 20, 20, 21, 21, 21, 21], [22, 22, 21, 21, 21, 21], [23, 21, 21, 21, 21], [21, 21, 21, 21], [24, 24, 25], [26, 25], [25], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0936 w150MassD6Chunk0936_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0936 w150MassD6Chunk0936_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0936 w150MassD6Chunk0936_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0936 w150MassD6Chunk0936_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0936 w150MassD6Chunk0936_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0937 w150MassD6Chunk0937_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0937 w150MassD6Chunk0937_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0937 w150MassD6Chunk0937_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0937 w150MassD6Chunk0937_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0937 w150MassD6Chunk0937_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨5, by decide⟩],
    161390602950985728260057078055548276952162759379519604105895776595992626120851716095595944757991274342043529939452428288⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_misc : w150D6Packet0541Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_vertices01 : sliceAll w150D6Packet0541Packet.geometry.vertices (fastVertexTest w150D6Packet0541Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_vertices02 : sliceAll w150D6Packet0541Packet.geometry.vertices (fastVertexTest w150D6Packet0541Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_vertices03 : sliceAll w150D6Packet0541Packet.geometry.vertices (fastVertexTest w150D6Packet0541Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_vertices04 : sliceAll w150D6Packet0541Packet.geometry.vertices (fastVertexTest w150D6Packet0541Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_vertices05 : sliceAll w150D6Packet0541Packet.geometry.vertices (fastVertexTest w150D6Packet0541Packet witness150Geometry) 16 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_vertices_all : sliceLedger w150D6Packet0541Packet.geometry.vertices (fastVertexTest w150D6Packet0541Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0541_vertices01, w150D6Packet0541_vertices02, w150D6Packet0541_vertices03, w150D6Packet0541_vertices04, w150D6Packet0541_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_vertices_all_standard : sliceLedger w150D6Packet0541Packet.geometry.vertices (w150D6Packet0541Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0541_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_planes01 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_planes02 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_planes03 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_planes04 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_planes05 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_planes06 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_planes07 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_planes08 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_planes09 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_planes_all : sliceLedger w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0541_planes01, w150D6Packet0541_planes02, w150D6Packet0541_planes03, w150D6Packet0541_planes04, w150D6Packet0541_planes05, w150D6Packet0541_planes06, w150D6Packet0541_planes07, w150D6Packet0541_planes08, w150D6Packet0541_planes09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_pairs01 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_pairs02 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_pairs03 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_pairs04 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_pairs05 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_pairs06 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_pairs07 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 24 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_pairs_all : sliceLedger (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0541_pairs01, w150D6Packet0541_pairs02, w150D6Packet0541_pairs03, w150D6Packet0541_pairs04, w150D6Packet0541_pairs05, w150D6Packet0541_pairs06, w150D6Packet0541_pairs07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_volumes01 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_volumes02 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_volumes03 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_volumes04 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_volumes05 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_volumes06 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_volumes07 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_volumes08 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_volumes09 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_volumes_all : sliceLedger (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0541_volumes01, w150D6Packet0541_volumes02, w150D6Packet0541_volumes03, w150D6Packet0541_volumes04, w150D6Packet0541_volumes05, w150D6Packet0541_volumes06, w150D6Packet0541_volumes07, w150D6Packet0541_volumes08, w150D6Packet0541_volumes09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0541 : List (ChamberPacket 5) := [w150D6Packet0541Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_checked : w150D6Packet0541.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0541_misc w150D6Packet0541_vertices_all_standard w150D6Packet0541_planes_all w150D6Packet0541_pairs_all w150D6Packet0541_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0541_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0541) 32651735040000000000000 1222343995200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0542 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6804, 7208, 8016, 9420, 9470, 9482], 14⟩, [⟨![1576, 1576, 1576, 2016, 2028, 2028], 3⟩, ⟨![524, 524, 524, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 558, 558, 672, 678, 678], 1⟩, ⟨![524, 524, 524, 672, 678, 678], 1⟩, ⟨![524, 524, 524, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 9, 7], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 10, 8, 2, 9, 7], ![0, 10, 8, 2, 3, 6], ![0, 10, 8, 2, 7, 6], ![0, 10, 11, 8, 3, 6]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 68952⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 68952⟩⟩, [0, 1, 4], [2, 5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨52, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨114648, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨52, 0⟩, ⟨52, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨80376, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 50⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 114648⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34272⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨80376, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 149328⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [1, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨6, by decide⟩],
    161390602950985728260057078055548276952162759379519597365909109808332677454097944340688276348705168706900409663566643200⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0542_fast : w150D6Packet0542.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0542_checked : w150D6Packet0542.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0542_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0542_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0542) 32651735040000000000000 979353600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0543 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4568, 5080, 6088, 6728, 6764, 6772], 10⟩, [⟨![456, 560, 560, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 558, 558, 672, 678, 678], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 2, 7, 8, 9], ![0, 6, 2, 4, 8, 9], ![0, 6, 2, 4, 5, 8]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 25⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 29016⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 50⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 92304⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 68952⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨114648, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨0, by decide⟩],
    161390602950985728260057078055548276952162759379519381686335772603214320117977248183642887251549788382320560834684649472⟩,
  ⟨⟨⟨![2742, 2746, 3956, 4036, 4058, 4062], 6⟩, [⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨1, by decide⟩],
    161390602950985728260057078055548276952162759379515930813162377321320602740046109670916661697063703189042979572572749824⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0543_fast : w150D6Packet0543.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0543_checked : w150D6Packet0543.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0543_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0543_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0543) 32651735040000000000000 29145600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0544 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6576, 6672, 6864, 9436, 9656, 11196], 14⟩, [⟨![456, 456, 456, 676, 676, 880], 1⟩, ⟨![456, 456, 456, 672, 676, 884], 1⟩, ⟨![456, 456, 456, 672, 774, 786], 1⟩, ⟨![1466, 1466, 1466, 2016, 2028, 2358], 3⟩, ⟨![456, 505, 505, 672, 676, 786], 1⟩, ⟨![456, 456, 554, 672, 676, 786], 1⟩, ⟨![456, 456, 456, 676, 770, 786], 1⟩, ⟨![456, 456, 550, 676, 676, 786], 1⟩, ⟨![1462, 1462, 1462, 2028, 2028, 2358], 3⟩, ⟨![456, 503, 503, 676, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩], ⟨37212, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨35860, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨35860, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨33124, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨6, by decide⟩],
    161390602950985728260057078055548276951925617180761580537668303218694833285568219167000712882838465209995323849949839360⟩,
  ⟨⟨⟨![5634, 5783, 6081, 8227, 8423, 9052], 12⟩, [⟨![456, 456, 456, 744, 744, 744], 1⟩, ⟨![456, 456, 456, 723, 723, 786], 1⟩, ⟨![456, 456, 550, 676, 676, 786], 1⟩, ⟨![1462, 1462, 1462, 2028, 2028, 2358], 3⟩, ⟨![456, 503, 503, 676, 676, 786], 1⟩, ⟨![456, 456, 456, 676, 770, 786], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![524, 524, 524, 676, 676, 676], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 456, 456, 676, 778, 778], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩, ⟨13, 0⟩, ⟨34, 0⟩], ⟨81480, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨157, 0⟩, ⟨47, 0⟩, ⟨39, 0⟩, ⟨102, 0⟩], ⟨244440, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨157, 0⟩, ⟨47, 0⟩, ⟨39, 0⟩, ⟨102, 0⟩], ⟨169200, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨39, 0⟩, ⟨102, 0⟩], ⟨169200, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨1, by decide⟩],
    161390602950985728260056544058789296724642160624093061717867125919862036957659229335193989203059829181906024198930694144⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0544_fast : w150D6Packet0544.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0544_checked : w150D6Packet0544.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0544_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0544_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0544) 32651735040000000000000 4268621785200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0545 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3742, 3789, 3883, 5455, 5549, 6382], 8⟩, [⟨![456, 456, 456, 676, 676, 880], 1⟩, ⟨![456, 456, 456, 723, 723, 786], 1⟩, ⟨![456, 456, 550, 676, 676, 786], 1⟩, ⟨![1462, 1462, 1462, 2028, 2028, 2358], 3⟩, ⟨![456, 503, 503, 676, 676, 786], 1⟩, ⟨![456, 456, 456, 676, 770, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨2, by decide⟩],
    161390602950985728260056544058789296724405018425335038149639652542564244122375732406598757327907020049857818109428105216⟩,
  ⟨⟨⟨![3228, 3360, 4632, 4644, 4656, 4680], 7⟩, [⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨4, by decide⟩],
    161390602950985656588226396359379242601169171410347173801750689675029591373306200815794667793883945370396465577269919744⟩,
  ⟨⟨⟨![2784, 2832, 3972, 3984, 4008, 4020], 6⟩, [⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨5, by decide⟩],
    161390602950985656588226396359379242601169171410347173801750702229233062146667728487373514209216777575098347306084204544⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0545_fast : w150D6Packet0545.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0545_checked : w150D6Packet0545.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0545_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0545_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0545) 32651735040000000000000 275661906000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0546 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2796, 2820, 3972, 3990, 4002, 4020], 6⟩, [⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨6, by decide⟩],
    161390602950985656588226396359379242601169171410347173801750702229233065069671003149179350616547757381436718484358692864⟩,
  ⟨⟨⟨![2790, 2802, 3972, 4002, 4014, 4020], 6⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨7, by decide⟩],
    161390602950985656588226396359379242601169171410347173801750702229233065068957379302826370834474939425240646103255220224⟩,
  ⟨⟨⟨![2814, 2826, 3972, 3978, 3990, 4020], 6⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨8, by decide⟩],
    161390602950985656588226396359379242601169171410347173801750702229233065069715604639576409327529628361523212213964242944⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0546_fast : w150D6Packet0546.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0546_checked : w150D6Packet0546.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0546_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0546_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0546) 32651735040000000000000 111974400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0547 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4580, 4760, 6620, 6640, 6660, 6740], 10⟩, [⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 2, 8, 9], ![0, 6, 7, 2, 8, 4], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6516, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6516⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨13, by decide⟩],
    161390602950985656588226396359379242600220602615315079528840796165838420032172213101413740293272708842203641219259564032⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0547_fast : w150D6Packet0547.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0547_checked : w150D6Packet0547.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0547_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0547_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0547) 32651735040000000000000 97228800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0548 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5968, 6120, 8608, 8636, 8700, 8768], 13⟩, [⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 3, 7, 6], ![0, 1, 3, 7, 6, 8], ![0, 9, 1, 2, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 4, 6], ![0, 10, 2, 3, 7, 6], ![0, 10, 9, 2, 4, 5], ![0, 10, 11, 2, 4, 6], ![0, 10, 11, 2, 7, 6], ![0, 10, 11, 12, 4, 6], ![0, 10, 11, 9, 2, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3372⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 5, 6, 7], [4, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 8316⟩⟩, [5, 8], [6, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8316⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 6060⟩⟩, [5, 6, 7], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 7⟩, ⟨0, 8⟩], ⟨0, 18888⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 7428⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨9444, 0⟩⟩, [9, 10], [12]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [11], [12]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 3, 8, 8, 8, 8], [7, 3, 8, 8, 8, 8], [3, 8, 8, 8, 8], [6, 6, 6, 6], [9, 10, 11], [10, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨26, by decide⟩],
    161390602950985656588226396359379242600220602615315079528840808720041890805533740772992586708605541046905522948073848832⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0548_fast : w150D6Packet0548.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0548_checked : w150D6Packet0548.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0548_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0548_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0548) 32651735040000000000000 157593600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0549Packet : ChamberPacket 5 :=
  ⟨⟨⟨![6908, 7000, 9936, 9998, 10038, 10120], 15⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 3, 4, 5, 8], ![0, 1, 3, 9, 4, 8], ![0, 1, 3, 9, 4, 6], ![0, 1, 2, 3, 9, 6], ![0, 1, 2, 10, 7, 6], ![0, 1, 2, 10, 9, 6], ![0, 11, 1, 4, 5, 8], ![0, 12, 1, 2, 3, 5], ![0, 12, 1, 3, 5, 8], ![0, 12, 1, 3, 9, 8], ![0, 12, 1, 2, 3, 9], ![0, 12, 1, 2, 10, 9], ![0, 12, 11, 1, 9, 8], ![0, 12, 11, 1, 10, 9], ![0, 12, 11, 13, 9, 8], ![0, 12, 11, 14, 10, 9], ![0, 12, 11, 14, 13, 9], ![0, 12, 11, 1, 5, 8]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2916⟩⟩, [0, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 10], [3, 4, 5, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8316⟩⟩, [0, 1, 2, 10, 11], [6, 7, 8, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14], [9, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [3, 4, 5, 11, 12], [6, 7, 8, 13, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4044⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 6⟩, ⟨0, 8⟩], ⟨0, 19548⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6060⟩⟩, [10, 11, 12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 7⟩, ⟨0, 11⟩], ⟨0, 24948⟩⟩, [13, 15], [14, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 4⟩, ⟨0, 6⟩], ⟨0, 14832⟩⟩, [15, 16], [18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8316, 0⟩⟩, [15, 16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10116⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨5400, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 6, 6, 6, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 6, 6, 6, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 6, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [2, 2, 3, 3, 11, 11, 11, 11, 11, 4], [3, 6, 6, 11, 11, 11, 11, 11, 4], [6, 6, 11, 11, 11, 11, 11, 4], [12, 11, 11, 11, 11, 11, 4], [11, 11, 11, 11, 11, 4], [12, 13, 14, 14, 15], [13, 14, 14, 15], [16, 16, 15], [17, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨47, by decide⟩],
    161390602950985656588226396359379242600220602615315079528840808720041893728537015434798423115936520853243894126348337152⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_misc : w150D6Packet0549Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_vertices01 : sliceAll w150D6Packet0549Packet.geometry.vertices (fastVertexTest w150D6Packet0549Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_vertices02 : sliceAll w150D6Packet0549Packet.geometry.vertices (fastVertexTest w150D6Packet0549Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_vertices03 : sliceAll w150D6Packet0549Packet.geometry.vertices (fastVertexTest w150D6Packet0549Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_vertices04 : sliceAll w150D6Packet0549Packet.geometry.vertices (fastVertexTest w150D6Packet0549Packet witness150Geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_vertices_all : sliceLedger w150D6Packet0549Packet.geometry.vertices (fastVertexTest w150D6Packet0549Packet witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0549_vertices01, w150D6Packet0549_vertices02, w150D6Packet0549_vertices03, w150D6Packet0549_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_vertices_all_standard : sliceLedger w150D6Packet0549Packet.geometry.vertices (w150D6Packet0549Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0549_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_planes01 : sliceAll w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_planes02 : sliceAll w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_planes03 : sliceAll w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_planes04 : sliceAll w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_planes05 : sliceAll w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_planes06 : sliceAll w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_planes_all : sliceLedger w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0549_planes01, w150D6Packet0549_planes02, w150D6Packet0549_planes03, w150D6Packet0549_planes04, w150D6Packet0549_planes05, w150D6Packet0549_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_pairs01 : sliceAll (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_pairs02 : sliceAll (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_pairs03 : sliceAll (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_pairs04 : sliceAll (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_pairs05 : sliceAll (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_pairs06 : sliceAll (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 20 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_pairs_all : sliceLedger (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0549_pairs01, w150D6Packet0549_pairs02, w150D6Packet0549_pairs03, w150D6Packet0549_pairs04, w150D6Packet0549_pairs05, w150D6Packet0549_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_volumes01 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_volumes02 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_volumes03 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_volumes04 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_volumes05 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_volumes06 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_volumes07 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_volumes_all : sliceLedger (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0549_volumes01, w150D6Packet0549_volumes02, w150D6Packet0549_volumes03, w150D6Packet0549_volumes04, w150D6Packet0549_volumes05, w150D6Packet0549_volumes06, w150D6Packet0549_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0549 : List (ChamberPacket 5) := [w150D6Packet0549Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_checked : w150D6Packet0549.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0549_misc w150D6Packet0549_vertices_all_standard w150D6Packet0549_planes_all w150D6Packet0549_pairs_all w150D6Packet0549_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0549_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0549) 32651735040000000000000 132480000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0550 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4610, 4630, 6620, 6690, 6710, 6740], 10⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 4], ![0, 6, 7, 8, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4512, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2256⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨1, by decide⟩],
    161390602950985656588226396359379242600220602615315079528840808720041893727823391588445443333863702897047821745244864512⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0550_fast : w150D6Packet0550.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0550_checked : w150D6Packet0550.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0550_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0550_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0550) 32651735040000000000000 24307200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0551Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8320, 8364, 11958, 11980, 12030, 12148], 18⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![456, 456, 670, 670, 672, 676], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![1368, 1368, 2012, 2012, 2012, 2028], 3⟩, ⟨![472, 472, 660, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 4, 7, 8], ![0, 1, 9, 4, 5, 7], ![0, 1, 9, 4, 7, 8], ![0, 1, 9, 10, 4, 8], ![0, 1, 9, 10, 11, 8], ![0, 12, 1, 2, 7, 8], ![0, 12, 1, 9, 7, 8], ![0, 12, 1, 9, 11, 8], ![0, 12, 13, 2, 7, 8], ![0, 14, 1, 9, 10, 11], ![0, 14, 12, 1, 9, 11], ![0, 14, 9, 4, 5, 7], ![0, 14, 9, 4, 7, 8], ![0, 14, 9, 10, 4, 8], ![0, 14, 9, 10, 11, 8], ![0, 14, 15, 4, 5, 7], ![0, 14, 15, 4, 7, 8], ![0, 14, 15, 13, 7, 8], ![0, 14, 12, 9, 7, 8], ![0, 14, 12, 9, 11, 8], ![0, 14, 12, 13, 7, 8]], [
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 11712⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 11712⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 5856⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [12, 13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 4⟩], ⟨0, 11712⟩⟩, [2, 4], [3, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 5⟩], ⟨0, 11712⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 7⟩], ⟨0, 17568⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 3⟩], ⟨0, 2928⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 2⟩, ⟨0, 10⟩, ⟨0, 5⟩], ⟨0, 15960⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2928⟩⟩, [8, 9, 10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [8, 9, 10, 11], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2928⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 25404⟩⟩, [12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨10, 0⟩, ⟨9, 0⟩, ⟨7, 0⟩, ⟨11, 0⟩], ⟨25404, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨10, 0⟩, ⟨9, 0⟩, ⟨8, 0⟩, ⟨10, 0⟩], ⟨25404, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 10⟩, ⟨0, 7⟩, ⟨0, 10⟩, ⟨0, 10⟩], ⟨0, 25404⟩⟩, [14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨7, 0⟩, ⟨9, 0⟩, ⟨7, 0⟩, ⟨11, 0⟩], ⟨25404, 0⟩⟩, [14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨27, 0⟩, ⟨27, 0⟩, ⟨23, 0⟩, ⟨31, 0⟩], ⟨76212, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨24, 0⟩, ⟨25, 0⟩, ⟨24, 0⟩, ⟨32, 0⟩], ⟨76212, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨25404, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 13⟩, ⟨0, 5⟩, ⟨0, 13⟩, ⟨0, 9⟩], ⟨0, 25404⟩⟩, [21, 22], [23]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 10, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 10, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [10, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 17, 17, 18, 18, 18, 19, 19, 19], [17, 17, 18, 18, 18, 19, 19, 19], [20, 18, 18, 18, 19, 19, 19], [18, 18, 18, 19, 19, 19], [21, 22, 23, 23, 23], [22, 23, 23, 23], [23, 23, 23], [24, 25], [25], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨25, by decide⟩],
    161390602950985656588226396359379242600220602615315079528840808720041893728581616925195481826918391833330387855953887232⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_misc : w150D6Packet0551Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_vertices01 : sliceAll w150D6Packet0551Packet.geometry.vertices (fastVertexTest w150D6Packet0551Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_vertices02 : sliceAll w150D6Packet0551Packet.geometry.vertices (fastVertexTest w150D6Packet0551Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_vertices03 : sliceAll w150D6Packet0551Packet.geometry.vertices (fastVertexTest w150D6Packet0551Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_vertices04 : sliceAll w150D6Packet0551Packet.geometry.vertices (fastVertexTest w150D6Packet0551Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_vertices_all : sliceLedger w150D6Packet0551Packet.geometry.vertices (fastVertexTest w150D6Packet0551Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0551_vertices01, w150D6Packet0551_vertices02, w150D6Packet0551_vertices03, w150D6Packet0551_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_vertices_all_standard : sliceLedger w150D6Packet0551Packet.geometry.vertices (w150D6Packet0551Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0551_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_planes01 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_planes02 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_planes03 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_planes04 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_planes05 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_planes06 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_planes07 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_planes08 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_planes09 : sliceAll w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_planes_all : sliceLedger w150D6Packet0551Packet.geometry.planes (fun G => G.check w150D6Packet0551Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0551_planes01, w150D6Packet0551_planes02, w150D6Packet0551_planes03, w150D6Packet0551_planes04, w150D6Packet0551_planes05, w150D6Packet0551_planes06, w150D6Packet0551_planes07, w150D6Packet0551_planes08, w150D6Packet0551_planes09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_pairs01 : sliceAll (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_pairs02 : sliceAll (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_pairs03 : sliceAll (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_pairs04 : sliceAll (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_pairs05 : sliceAll (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_pairs06 : sliceAll (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_pairs_all : sliceLedger (List.range w150D6Packet0551Packet.geometry.faces.length) w150D6Packet0551Packet.pairTests 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0551_pairs01, w150D6Packet0551_pairs02, w150D6Packet0551_pairs03, w150D6Packet0551_pairs04, w150D6Packet0551_pairs05, w150D6Packet0551_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_volumes01 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_volumes02 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_volumes03 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_volumes04 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_volumes05 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_volumes06 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_volumes07 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_volumes08 : sliceAll (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_volumes_all : sliceLedger (List.finRange w150D6Packet0551Packet.masses.length) (w150D6Packet0551Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0551_volumes01, w150D6Packet0551_volumes02, w150D6Packet0551_volumes03, w150D6Packet0551_volumes04, w150D6Packet0551_volumes05, w150D6Packet0551_volumes06, w150D6Packet0551_volumes07, w150D6Packet0551_volumes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0551 : List (ChamberPacket 5) := [w150D6Packet0551Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_checked : w150D6Packet0551.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0551_misc w150D6Packet0551_vertices_all_standard w150D6Packet0551_planes_all w150D6Packet0551_pairs_all w150D6Packet0551_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0551_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0551) 32651735040000000000000 86092800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0552 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2744, 2864, 3968, 3976, 3984, 4064], 6⟩, [⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨26, by decide⟩],
    161390602950985656588226396359379242599746318217799032392385849411242834361605219244223276542967090578107229040254386176⟩,
  ⟨⟨⟨![4576, 4716, 6616, 6632, 6684, 6776], 10⟩, [⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3372, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2712, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨31, by decide⟩],
    161390602950985656588226396359379242599746318217799032392385861965446305134966746915802122958299922782809110769068670976⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0552_fast : w150D6Packet0552.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0552_checked : w150D6Packet0552.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0552_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0552_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0552) 32651735040000000000000 81100800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0553 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5960, 6064, 8604, 8660, 8700, 8812], 13⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 6, 3, 4], ![0, 9, 1, 6, 7, 4], ![0, 9, 10, 6, 3, 4], ![0, 9, 10, 6, 7, 4], ![0, 9, 10, 11, 7, 4], ![0, 9, 10, 11, 12, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨7428, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨6768, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨2028, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3372, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨1368, 0⟩⟩, [5, 7], [6, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2712, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨5400, 0⟩⟩, [9], [10]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1], [4, 4, 5, 5, 5, 5], [6, 5, 5, 5, 5], [5, 5, 5, 5], [6, 7, 7], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨42, by decide⟩],
    161390602950985656588226396359379242599746318217799032392385861965446308057970021577607959365630902589147481947343159296⟩,
  ⟨⟨⟨![2756, 2764, 3968, 4020, 4028, 4064], 6⟩, [⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨43, by decide⟩],
    161390602950985656588226396359379242599746318217799032392385861965446308057256397731254979583558084632951409566239686656⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0553_fast : w150D6Packet0553.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0553_checked : w150D6Packet0553.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0553_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0553_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0553) 32651735040000000000000 151142400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0554Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8266, 8334, 11946, 11974, 12036, 12244], 18⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 456, 670, 670, 672, 676], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![1368, 1368, 2012, 2012, 2012, 2028], 3⟩, ⟨![472, 472, 660, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 7, 9, 5], ![0, 1, 8, 7, 10, 9], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 11, 1, 3, 4, 5], ![0, 11, 1, 8, 9, 5], ![0, 11, 1, 8, 4, 5], ![0, 11, 12, 8, 9, 5], ![0, 11, 12, 8, 4, 5], ![0, 11, 12, 13, 9, 5], ![0, 14, 8, 7, 9, 5], ![0, 14, 8, 7, 10, 9], ![0, 14, 8, 6, 7, 5], ![0, 14, 8, 6, 4, 5], ![0, 14, 15, 7, 9, 5], ![0, 14, 15, 7, 10, 9], ![0, 14, 15, 13, 9, 5], ![0, 14, 12, 8, 9, 5], ![0, 14, 12, 8, 4, 5], ![0, 14, 12, 13, 9, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨2028, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 13, 14, 15, 16], [7, 8, 9, 10, 11, 12, 20, 21, 22]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 1368⟩⟩, [1, 5, 15], [2, 6, 16]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨912, 0⟩⟩, [3, 13], [4, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 912⟩⟩, [3, 4, 13, 14], [5, 6, 15, 16]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩], ⟨3396, 0⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [8, 10, 20], [9, 11, 21]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [10, 11, 20, 21], [12, 22]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨912, 0⟩⟩, [13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [17, 18], [19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨5, 0⟩], ⟨0, 2736⟩⟩, [17, 18, 19], [20, 21, 22]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [5, 6, 6, 12, 12, 12, 2, 2, 2], [6, 6, 12, 12, 12, 2, 2, 2], [4, 12, 12, 12, 2, 2, 2], [12, 12, 12, 2, 2, 2], [13, 14, 15, 15, 15], [14, 15, 15, 15], [15, 15, 15], [10, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨66, by decide⟩],
    161390602950985656588226396359379242599746318217799032392385861965446308058014623068005018076612773569233975676948709376⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_misc : w150D6Packet0554Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_vertices01 : sliceAll w150D6Packet0554Packet.geometry.vertices (fastVertexTest w150D6Packet0554Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_vertices02 : sliceAll w150D6Packet0554Packet.geometry.vertices (fastVertexTest w150D6Packet0554Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_vertices03 : sliceAll w150D6Packet0554Packet.geometry.vertices (fastVertexTest w150D6Packet0554Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_vertices04 : sliceAll w150D6Packet0554Packet.geometry.vertices (fastVertexTest w150D6Packet0554Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_vertices_all : sliceLedger w150D6Packet0554Packet.geometry.vertices (fastVertexTest w150D6Packet0554Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0554_vertices01, w150D6Packet0554_vertices02, w150D6Packet0554_vertices03, w150D6Packet0554_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_vertices_all_standard : sliceLedger w150D6Packet0554Packet.geometry.vertices (w150D6Packet0554Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0554_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_planes01 : sliceAll w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_planes02 : sliceAll w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_planes03 : sliceAll w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_planes04 : sliceAll w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_planes05 : sliceAll w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_planes06 : sliceAll w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_planes_all : sliceLedger w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0554_planes01, w150D6Packet0554_planes02, w150D6Packet0554_planes03, w150D6Packet0554_planes04, w150D6Packet0554_planes05, w150D6Packet0554_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_pairs01 : sliceAll (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_pairs02 : sliceAll (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_pairs03 : sliceAll (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_pairs04 : sliceAll (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_pairs05 : sliceAll (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_pairs06 : sliceAll (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 20 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_pairs_all : sliceLedger (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0554_pairs01, w150D6Packet0554_pairs02, w150D6Packet0554_pairs03, w150D6Packet0554_pairs04, w150D6Packet0554_pairs05, w150D6Packet0554_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_volumes01 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_volumes02 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_volumes03 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_volumes04 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_volumes05 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_volumes06 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_volumes07 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_volumes08 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_volumes_all : sliceLedger (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0554_volumes01, w150D6Packet0554_volumes02, w150D6Packet0554_volumes03, w150D6Packet0554_volumes04, w150D6Packet0554_volumes05, w150D6Packet0554_volumes06, w150D6Packet0554_volumes07, w150D6Packet0554_volumes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0554 : List (ChamberPacket 5) := [w150D6Packet0554Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_checked : w150D6Packet0554.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0554_misc w150D6Packet0554_vertices_all_standard w150D6Packet0554_planes_all w150D6Packet0554_pairs_all w150D6Packet0554_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0554_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0554) 32651735040000000000000 669734400 = true := by decide +kernel

end Goldbach.DS7.Finite

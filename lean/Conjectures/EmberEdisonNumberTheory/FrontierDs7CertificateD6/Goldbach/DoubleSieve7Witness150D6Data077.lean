import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data037

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data077 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0361Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7495, 7893, 8570, 9366, 10784, 13492], 16⟩, [⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 564, 564, 672, 888], 1⟩, ⟨![456, 456, 562, 562, 676, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 10, 3, 6, 4, 5], ![0, 10, 3, 6, 7, 5], ![0, 10, 3, 8, 6, 7], ![0, 10, 13, 8, 6, 7], ![0, 10, 13, 14, 6, 7], ![0, 10, 13, 14, 15, 7], ![0, 10, 14, 6, 4, 5], ![0, 10, 14, 6, 7, 5], ![0, 10, 14, 11, 4, 5], ![0, 10, 14, 11, 12, 5], ![0, 10, 14, 15, 7, 5], ![0, 10, 14, 15, 12, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 31104⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 31104⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 32928⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 51036⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 51⟩], ⟨0, 31332⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 51036⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 51036⟩⟩, [6, 16], [7, 17]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 408⟩], ⟨0, 250656⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 408⟩], ⟨0, 266160⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 51⟩], ⟨0, 50304⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 51⟩], ⟨0, 82368⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 8016⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩], ⟨34272, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 4008⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨204, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 2499⟩], ⟨0, 1586304⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨102, 0⟩], ⟨11628, 0⟩⟩, [14, 15, 18], [16, 17, 19]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 51⟩], ⟨0, 82368⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 51⟩], ⟨0, 31332⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12], [10, 11, 11, 11, 12, 12, 12, 12, 12, 12], [11, 11, 11, 12, 12, 12, 12, 12, 12], [13, 13, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [16, 17, 17, 18, 18], [17, 17, 18, 18], [8, 19, 19], [19, 19], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0638 w150MassD6Chunk0638_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0638 w150MassD6Chunk0638_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0638 w150MassD6Chunk0638_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0638 w150MassD6Chunk0638_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0638 w150MassD6Chunk0638_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0639 w150MassD6Chunk0639_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0639 w150MassD6Chunk0639_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0639 w150MassD6Chunk0639_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0639 w150MassD6Chunk0639_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0639 w150MassD6Chunk0639_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0640 w150MassD6Chunk0640_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0640 w150MassD6Chunk0640_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0640 w150MassD6Chunk0640_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0640 w150MassD6Chunk0640_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0640 w150MassD6Chunk0640_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨0, by decide⟩],
    161390602950985728260060282036118072660614322885869807153830904526115163673210692198551545612102823028496577220889804800⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_misc : w150D6Packet0361Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_vertices01 : sliceAll w150D6Packet0361Packet.geometry.vertices (fastVertexTest w150D6Packet0361Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_vertices02 : sliceAll w150D6Packet0361Packet.geometry.vertices (fastVertexTest w150D6Packet0361Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_vertices03 : sliceAll w150D6Packet0361Packet.geometry.vertices (fastVertexTest w150D6Packet0361Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_vertices04 : sliceAll w150D6Packet0361Packet.geometry.vertices (fastVertexTest w150D6Packet0361Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_vertices_all : sliceLedger w150D6Packet0361Packet.geometry.vertices (fastVertexTest w150D6Packet0361Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0361_vertices01, w150D6Packet0361_vertices02, w150D6Packet0361_vertices03, w150D6Packet0361_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_vertices_all_standard : sliceLedger w150D6Packet0361Packet.geometry.vertices (w150D6Packet0361Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0361_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_planes01 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_planes02 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_planes03 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_planes04 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_planes05 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_planes06 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_planes07 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_planes_all : sliceLedger w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0361_planes01, w150D6Packet0361_planes02, w150D6Packet0361_planes03, w150D6Packet0361_planes04, w150D6Packet0361_planes05, w150D6Packet0361_planes06, w150D6Packet0361_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_pairs01 : sliceAll (List.range w150D6Packet0361Packet.geometry.faces.length) w150D6Packet0361Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_pairs02 : sliceAll (List.range w150D6Packet0361Packet.geometry.faces.length) w150D6Packet0361Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_pairs03 : sliceAll (List.range w150D6Packet0361Packet.geometry.faces.length) w150D6Packet0361Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_pairs04 : sliceAll (List.range w150D6Packet0361Packet.geometry.faces.length) w150D6Packet0361Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_pairs05 : sliceAll (List.range w150D6Packet0361Packet.geometry.faces.length) w150D6Packet0361Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_pairs_all : sliceLedger (List.range w150D6Packet0361Packet.geometry.faces.length) w150D6Packet0361Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0361_pairs01, w150D6Packet0361_pairs02, w150D6Packet0361_pairs03, w150D6Packet0361_pairs04, w150D6Packet0361_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_volumes01 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_volumes02 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_volumes03 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_volumes04 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_volumes05 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_volumes06 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_volumes07 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_volumes_all : sliceLedger (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0361_volumes01, w150D6Packet0361_volumes02, w150D6Packet0361_volumes03, w150D6Packet0361_volumes04, w150D6Packet0361_volumes05, w150D6Packet0361_volumes06, w150D6Packet0361_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0361 : List (ChamberPacket 5) := [w150D6Packet0361Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_checked : w150D6Packet0361.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0361_misc w150D6Packet0361_vertices_all_standard w150D6Packet0361_planes_all w150D6Packet0361_pairs_all w150D6Packet0361_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0361_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0361) 32651735040000000000000 177256051200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0362Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8621, 9163, 9858, 10654, 12132, 14372], 18⟩, [⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 9, 6, 5], ![0, 1, 10, 9, 8, 5], ![0, 1, 10, 11, 9, 8], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 3, 6, 5], ![0, 1, 12, 10, 6, 5], ![0, 13, 12, 3, 4, 5], ![0, 13, 12, 3, 6, 5], ![0, 13, 12, 10, 6, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 15, 4, 5], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 5], ![0, 16, 2, 7, 4, 5], ![0, 16, 2, 7, 8, 5], ![0, 16, 2, 9, 6, 5], ![0, 16, 2, 9, 8, 5], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 5], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 7, 4, 5], ![0, 16, 17, 7, 8, 5], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 49⟩], ⟨0, 133422⟩⟩, [0, 9, 12, 15, 18, 24], [1, 10, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [0, 1, 18, 19], [2, 3, 20, 21]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3486⟩⟩, [0, 1, 2, 18, 19, 20, 27], [3, 4, 5, 21, 22, 23, 28]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 28⟩, ⟨0, 15⟩], ⟨0, 74160⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨37, 0⟩], ⟨16476, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨53724, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 28⟩, ⟨0, 32⟩, ⟨0, 28⟩, ⟨0, 15⟩], ⟨0, 74160⟩⟩, [2, 3, 20, 21], [4, 5, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨0, 37392⟩⟩, [4, 22], [5, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 49⟩, ⟨0, 16⟩, ⟨0, 48⟩, ⟨0, 424⟩], ⟨0, 354912⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 424⟩], ⟨0, 316968⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨53, 0⟩], ⟨44364, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 49⟩], ⟨0, 133422⟩⟩, [9, 10, 12, 13], [11, 14]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨98, 0⟩, ⟨47, 0⟩, ⟨98, 0⟩], ⟨199248, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 27276⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨47, 0⟩, ⟨98, 0⟩, ⟨47, 0⟩, ⟨98, 0⟩], ⟨199248, 0⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨5400, 0⟩⟩, [18, 19, 20, 21, 22, 23, 27, 28], [24, 25, 26, 29]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨53724, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 27276⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 12, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [0, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [0, 1, 1, 2, 2, 16, 16, 16, 17, 17, 17], [1, 1, 2, 2, 16, 16, 16, 17, 17, 17], [2, 7, 7, 16, 16, 16, 17, 17, 17], [7, 7, 16, 16, 16, 17, 17, 17], [8, 16, 16, 16, 17, 17, 17], [16, 16, 16, 17, 17, 17], [0, 15, 18, 18, 18], [15, 18, 18, 18], [18, 18, 18], [2, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨9, by decide⟩],
    161390602950985728260060282036118072660614322885869807153728060491282588295575832400070496722155425642549040825659031552⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_misc : w150D6Packet0362Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_vertices01 : sliceAll w150D6Packet0362Packet.geometry.vertices (fastVertexTest w150D6Packet0362Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_vertices02 : sliceAll w150D6Packet0362Packet.geometry.vertices (fastVertexTest w150D6Packet0362Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_vertices03 : sliceAll w150D6Packet0362Packet.geometry.vertices (fastVertexTest w150D6Packet0362Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_vertices04 : sliceAll w150D6Packet0362Packet.geometry.vertices (fastVertexTest w150D6Packet0362Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_vertices05 : sliceAll w150D6Packet0362Packet.geometry.vertices (fastVertexTest w150D6Packet0362Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_vertices_all : sliceLedger w150D6Packet0362Packet.geometry.vertices (fastVertexTest w150D6Packet0362Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0362_vertices01, w150D6Packet0362_vertices02, w150D6Packet0362_vertices03, w150D6Packet0362_vertices04, w150D6Packet0362_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_vertices_all_standard : sliceLedger w150D6Packet0362Packet.geometry.vertices (w150D6Packet0362Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0362_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_planes01 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_planes02 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_planes03 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_planes04 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_planes05 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_planes06 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_planes07 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 18 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_planes_all : sliceLedger w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0362_planes01, w150D6Packet0362_planes02, w150D6Packet0362_planes03, w150D6Packet0362_planes04, w150D6Packet0362_planes05, w150D6Packet0362_planes06, w150D6Packet0362_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_pairs01 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_pairs02 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_pairs03 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_pairs04 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_pairs05 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_pairs06 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_pairs07 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_pairs08 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_pairs_all : sliceLedger (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0362_pairs01, w150D6Packet0362_pairs02, w150D6Packet0362_pairs03, w150D6Packet0362_pairs04, w150D6Packet0362_pairs05, w150D6Packet0362_pairs06, w150D6Packet0362_pairs07, w150D6Packet0362_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_volumes01 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_volumes02 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_volumes03 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_volumes04 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_volumes05 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_volumes06 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_volumes07 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_volumes08 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_volumes09 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_volumes10 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_volumes_all : sliceLedger (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0362_volumes01, w150D6Packet0362_volumes02, w150D6Packet0362_volumes03, w150D6Packet0362_volumes04, w150D6Packet0362_volumes05, w150D6Packet0362_volumes06, w150D6Packet0362_volumes07, w150D6Packet0362_volumes08, w150D6Packet0362_volumes09, w150D6Packet0362_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0362 : List (ChamberPacket 5) := [w150D6Packet0362Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_checked : w150D6Packet0362.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0362_misc w150D6Packet0362_vertices_all_standard w150D6Packet0362_planes_all w150D6Packet0362_pairs_all w150D6Packet0362_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0362_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0362) 32651735040000000000000 242677591200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0363Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11631, 12337, 12810, 14094, 16176, 19352], 24⟩, [⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 3, 6, 5], ![0, 1, 11, 9, 4, 5], ![0, 1, 11, 9, 10, 5], ![0, 1, 11, 12, 6, 5], ![0, 1, 11, 12, 10, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 15, 4, 5], ![0, 13, 14, 15, 16, 5], ![0, 13, 14, 17, 6, 5], ![0, 13, 14, 17, 16, 5], ![0, 13, 18, 14, 3, 6], ![0, 13, 18, 14, 17, 6], ![0, 13, 18, 7, 3, 6], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 3, 6], ![0, 19, 13, 15, 4, 5], ![0, 19, 13, 15, 16, 5], ![0, 19, 13, 2, 4, 5], ![0, 19, 8, 2, 4, 5], ![0, 19, 8, 9, 4, 5], ![0, 19, 8, 9, 10, 5], ![0, 19, 20, 15, 4, 5], ![0, 19, 20, 15, 16, 5], ![0, 19, 20, 9, 4, 5], ![0, 19, 20, 9, 10, 5], ![0, 19, 20, 21, 16, 5], ![0, 19, 20, 21, 10, 5], ![0, 22, 14, 3, 4, 5], ![0, 22, 14, 3, 6, 5], ![0, 22, 14, 15, 4, 5], ![0, 22, 14, 15, 16, 5], ![0, 22, 14, 17, 6, 5], ![0, 22, 14, 17, 16, 5], ![0, 22, 11, 3, 4, 5], ![0, 22, 11, 3, 6, 5], ![0, 22, 11, 9, 4, 5], ![0, 22, 11, 9, 10, 5], ![0, 22, 11, 12, 6, 5], ![0, 22, 11, 12, 10, 5], ![0, 22, 20, 15, 4, 5], ![0, 22, 20, 15, 16, 5], ![0, 22, 20, 9, 4, 5], ![0, 22, 20, 9, 10, 5], ![0, 22, 20, 21, 16, 5], ![0, 22, 20, 21, 10, 5], ![0, 22, 23, 17, 6, 5], ![0, 22, 23, 17, 16, 5], ![0, 22, 23, 12, 6, 5], ![0, 22, 23, 12, 10, 5], ![0, 22, 23, 21, 16, 5], ![0, 22, 23, 21, 10, 5]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 49⟩, ⟨0, 16⟩, ⟨0, 48⟩, ⟨0, 424⟩], ⟨0, 354912⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 424⟩], ⟨0, 316968⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨53, 0⟩], ⟨44364, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨32, 0⟩, ⟨28, 0⟩, ⟨15, 0⟩], ⟨74160, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 23⟩, ⟨0, 19⟩], ⟨0, 40488⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 36, 37, 40, 42, 43, 44, 45, 46, 47, 54, 56, 57], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 41, 48, 49, 50, 51, 52, 53, 55, 58, 59]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 13512⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩], ⟨133422, 0⟩⟩, [3, 27], [4, 5, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩], ⟨133422, 0⟩⟩, [4, 8, 28, 32, 44, 50], [5, 9, 29, 33, 45, 51]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨0, 37392⟩⟩, [6, 36, 42], [7, 37, 43]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3486, 0⟩⟩, [6, 7, 10, 42, 43, 46, 56], [8, 9, 11, 44, 45, 47, 57]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨28, 0⟩, ⟨32, 0⟩, ⟨28, 0⟩, ⟨15, 0⟩], ⟨74160, 0⟩⟩, [6, 7, 42, 43], [10, 11, 46, 47]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [8, 9, 44, 45], [10, 11, 46, 47]⟩,
      ⟨⟨![⟨0, 1470⟩, ⟨0, 5346⟩, ⟨0, 931⟩, ⟨0, 4415⟩, ⟨0, 47481⟩], ⟨0, 38543688⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨60, 0⟩, ⟨0, 931⟩, ⟨0, 947⟩, ⟨1938, 0⟩], ⟨315252, 0⟩⟩, [12, 13, 16], [14, 15, 17]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 258⟩, ⟨0, 931⟩, ⟨0, 1151⟩, ⟨0, 969⟩], ⟨0, 1970568⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 969⟩], ⟨0, 698328⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨144, 0⟩, ⟨144, 0⟩, ⟨931, 0⟩, ⟨1151, 0⟩, ⟨969, 0⟩], ⟨1970568, 0⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨57, 0⟩], ⟨44820, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨19, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨47160, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 49⟩, ⟨0, 57⟩, ⟨0, 0⟩], ⟨0, 63612⟩⟩, [14, 24, 30, 38, 48], [15, 25, 31, 39, 49]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 106⟩, ⟨0, 0⟩, ⟨0, 68⟩, ⟨0, 969⟩], ⟨0, 761940⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 5580⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩], ⟨11160, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨23, 0⟩, ⟨57, 0⟩], ⟨66024, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨0, 456⟩], ⟨0, 358560⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 456⟩], ⟨0, 316152⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨49, 0⟩, ⟨57, 0⟩, ⟨0, 0⟩], ⟨63612, 0⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨55, 0⟩, ⟨63, 0⟩, ⟨4, 0⟩], ⟨77100, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩, ⟨102, 0⟩], ⟨216720, 0⟩⟩, [24, 25, 26], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 33⟩], ⟨0, 16020⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨12, 0⟩], ⟨0, 23148⟩⟩, [27, 28, 29], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6744, 0⟩⟩, [30, 31, 34, 36, 37, 38, 39, 40, 41, 48, 49, 52, 54, 55, 58], [32, 33, 35, 42, 43, 44, 45, 46, 47, 50, 51, 53, 56, 57, 59]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨86, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩, ⟨102, 0⟩], ⟨216720, 0⟩⟩, [30, 31, 48, 49], [34, 35, 52, 53]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨4, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨12, 0⟩], ⟨0, 23148⟩⟩, [32, 33, 50, 51], [34, 35, 52, 53]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 16⟩, ⟨0, 20⟩, ⟨0, 17⟩], ⟨0, 33744⟩⟩, [36, 37], [40, 41]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨7200, 0⟩⟩, [36, 37, 38, 39, 40, 41, 54, 55], [48, 49, 50, 51, 52, 53, 58, 59]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨26, 0⟩, ⟨19, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨47160, 0⟩⟩, [36, 37, 38, 39, 40, 41], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 51⟩], ⟨0, 37620⟩⟩, [38, 39], [40, 41]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 13512⟩⟩, [42, 43, 44, 45, 46, 47], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 33⟩], ⟨0, 16020⟩⟩, [48, 49, 50, 51, 52, 53], [54, 55, 56, 57, 58, 59]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 12, 12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 12, 12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 13, 13, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 13, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [14, 15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [21, 22, 22, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [22, 22, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [15, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [23, 24, 25, 25, 25, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [24, 25, 25, 25, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [25, 25, 25, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [26, 27, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [27, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [21, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [29, 29, 29, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [7, 7, 32, 32, 32, 32, 32, 32, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [9, 32, 32, 32, 32, 32, 32, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [32, 32, 32, 32, 32, 32, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [21, 33, 33, 34, 34, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [33, 33, 34, 34, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [9, 35, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [35, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [33, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [10, 5, 5, 36, 36, 33, 33, 33, 33, 33, 33, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38], [5, 5, 36, 36, 33, 33, 33, 33, 33, 33, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38], [21, 39, 39, 33, 33, 33, 33, 33, 33, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38], [39, 39, 33, 33, 33, 33, 33, 33, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38], [5, 33, 33, 33, 33, 33, 33, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38], [33, 33, 33, 33, 33, 33, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38], [10, 11, 11, 12, 12, 5, 5, 5, 5, 5, 5, 40, 40, 40, 40, 40, 40], [11, 11, 12, 12, 5, 5, 5, 5, 5, 5, 40, 40, 40, 40, 40, 40], [9, 13, 13, 5, 5, 5, 5, 5, 5, 40, 40, 40, 40, 40, 40], [13, 13, 5, 5, 5, 5, 5, 5, 40, 40, 40, 40, 40, 40], [11, 5, 5, 5, 5, 5, 5, 40, 40, 40, 40, 40, 40], [5, 5, 5, 5, 5, 5, 40, 40, 40, 40, 40, 40], [21, 33, 33, 34, 34, 41, 41, 41, 41, 41, 41], [33, 33, 34, 34, 41, 41, 41, 41, 41, 41], [9, 35, 35, 41, 41, 41, 41, 41, 41], [35, 35, 41, 41, 41, 41, 41, 41], [33, 41, 41, 41, 41, 41, 41], [41, 41, 41, 41, 41, 41], [5, 33, 33, 37, 37], [33, 33, 37, 37], [11, 5, 5], [5, 5], [33], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0644 w150MassD6Chunk0644_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0645 w150MassD6Chunk0645_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0645 w150MassD6Chunk0645_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0645 w150MassD6Chunk0645_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0645 w150MassD6Chunk0645_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0645 w150MassD6Chunk0645_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0646 w150MassD6Chunk0646_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0646 w150MassD6Chunk0646_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0646 w150MassD6Chunk0646_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0646 w150MassD6Chunk0646_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0646 w150MassD6Chunk0646_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0647 w150MassD6Chunk0647_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨21, by decide⟩],
    161390602950985728260060282036118072660614322885869807153728060491282588295576006624641711205541402036894479578942144512⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0364Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7719, 8445, 9008, 9048, 10784, 12596], 16⟩, [⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 564, 564, 672, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 4], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 4], ![0, 1, 8, 11, 7, 4], ![0, 1, 8, 11, 10, 4], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 9, 4, 5], ![0, 1, 12, 9, 10, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 4], ![0, 15, 14, 3, 4, 5], ![0, 15, 12, 3, 4, 5], ![0, 15, 12, 9, 4, 5], ![0, 15, 12, 9, 10, 4]], [
      ⟨⟨![⟨0, 98⟩, ⟨0, 90⟩, ⟨0, 141⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 266844⟩⟩, [0, 13], [1, 2, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 9, 17], [3, 4, 5, 6, 7, 8, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 30420⟩⟩, [0, 1, 2, 12, 13, 14, 15], [9, 10, 11, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨27000, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [1, 3, 14], [2, 4, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 49⟩], ⟨0, 37392⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [3, 4, 5, 10, 18], [6, 7, 8, 11, 19]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨28, 0⟩, ⟨45, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨74160, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨15888, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 43⟩], ⟨0, 33360⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 119076⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3828⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [7, 9, 9, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [9, 9, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 3, 3, 3, 3, 4, 4, 4, 4], [7, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 11, 2, 2, 2, 2], [0, 0, 2, 2, 2, 2], [5, 2, 2, 2, 2], [2, 2, 2, 2], [12, 12, 12], [1, 1], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨12, by decide⟩],
    161390602950985728260060282036118072660614322885869800413741393703622639628822060645162828312869320007405920549773246464⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_misc : w150D6Packet0364Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_vertices01 : sliceAll w150D6Packet0364Packet.geometry.vertices (fastVertexTest w150D6Packet0364Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_vertices02 : sliceAll w150D6Packet0364Packet.geometry.vertices (fastVertexTest w150D6Packet0364Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_vertices03 : sliceAll w150D6Packet0364Packet.geometry.vertices (fastVertexTest w150D6Packet0364Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_vertices04 : sliceAll w150D6Packet0364Packet.geometry.vertices (fastVertexTest w150D6Packet0364Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_vertices_all : sliceLedger w150D6Packet0364Packet.geometry.vertices (fastVertexTest w150D6Packet0364Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0364_vertices01, w150D6Packet0364_vertices02, w150D6Packet0364_vertices03, w150D6Packet0364_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_vertices_all_standard : sliceLedger w150D6Packet0364Packet.geometry.vertices (w150D6Packet0364Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0364_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_planes01 : sliceAll w150D6Packet0364Packet.geometry.planes (fun G => G.check w150D6Packet0364Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_planes02 : sliceAll w150D6Packet0364Packet.geometry.planes (fun G => G.check w150D6Packet0364Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_planes03 : sliceAll w150D6Packet0364Packet.geometry.planes (fun G => G.check w150D6Packet0364Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_planes04 : sliceAll w150D6Packet0364Packet.geometry.planes (fun G => G.check w150D6Packet0364Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_planes05 : sliceAll w150D6Packet0364Packet.geometry.planes (fun G => G.check w150D6Packet0364Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_planes_all : sliceLedger w150D6Packet0364Packet.geometry.planes (fun G => G.check w150D6Packet0364Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0364_planes01, w150D6Packet0364_planes02, w150D6Packet0364_planes03, w150D6Packet0364_planes04, w150D6Packet0364_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_pairs01 : sliceAll (List.range w150D6Packet0364Packet.geometry.faces.length) w150D6Packet0364Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_pairs02 : sliceAll (List.range w150D6Packet0364Packet.geometry.faces.length) w150D6Packet0364Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_pairs03 : sliceAll (List.range w150D6Packet0364Packet.geometry.faces.length) w150D6Packet0364Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_pairs04 : sliceAll (List.range w150D6Packet0364Packet.geometry.faces.length) w150D6Packet0364Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_pairs05 : sliceAll (List.range w150D6Packet0364Packet.geometry.faces.length) w150D6Packet0364Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_pairs_all : sliceLedger (List.range w150D6Packet0364Packet.geometry.faces.length) w150D6Packet0364Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0364_pairs01, w150D6Packet0364_pairs02, w150D6Packet0364_pairs03, w150D6Packet0364_pairs04, w150D6Packet0364_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_volumes01 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_volumes02 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_volumes03 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_volumes04 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_volumes05 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_volumes06 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_volumes07 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_volumes_all : sliceLedger (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0364_volumes01, w150D6Packet0364_volumes02, w150D6Packet0364_volumes03, w150D6Packet0364_volumes04, w150D6Packet0364_volumes05, w150D6Packet0364_volumes06, w150D6Packet0364_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0364 : List (ChamberPacket 5) := [w150D6Packet0364Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_checked : w150D6Packet0364.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0364_misc w150D6Packet0364_vertices_all_standard w150D6Packet0364_planes_all w150D6Packet0364_pairs_all w150D6Packet0364_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0364_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0364) 32651735040000000000000 422668800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0365Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11661, 12735, 13392, 13512, 16176, 18924], 24⟩, [⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 564, 564, 672, 786], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![511, 511, 558, 558, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 558, 558, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 4], ![0, 1, 11, 6, 4, 5], ![0, 1, 11, 6, 7, 4], ![0, 1, 11, 9, 4, 5], ![0, 1, 11, 9, 10, 4], ![0, 1, 11, 12, 7, 4], ![0, 1, 11, 12, 10, 4], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 15, 4, 5], ![0, 13, 14, 15, 16, 5], ![0, 13, 17, 6, 4, 5], ![0, 13, 17, 6, 7, 4], ![0, 13, 17, 15, 4, 5], ![0, 13, 17, 15, 16, 5], ![0, 13, 17, 18, 7, 4], ![0, 13, 17, 18, 15, 4], ![0, 19, 11, 6, 4, 5], ![0, 19, 11, 6, 7, 4], ![0, 19, 11, 9, 4, 5], ![0, 19, 11, 9, 10, 4], ![0, 19, 11, 12, 7, 4], ![0, 19, 11, 12, 10, 4], ![0, 19, 20, 9, 4, 5], ![0, 19, 20, 9, 10, 4], ![0, 19, 20, 15, 4, 5], ![0, 19, 20, 15, 16, 5], ![0, 19, 20, 21, 10, 4], ![0, 19, 20, 21, 15, 4], ![0, 19, 17, 6, 4, 5], ![0, 19, 17, 6, 7, 4], ![0, 19, 17, 15, 4, 5], ![0, 19, 17, 15, 16, 5], ![0, 19, 17, 18, 7, 4], ![0, 19, 17, 18, 15, 4], ![0, 19, 22, 12, 7, 4], ![0, 19, 22, 12, 10, 4], ![0, 19, 22, 21, 10, 4], ![0, 19, 22, 21, 15, 4], ![0, 19, 22, 18, 7, 4], ![0, 19, 22, 18, 15, 4], ![0, 23, 8, 3, 4, 5], ![0, 23, 8, 9, 4, 5], ![0, 23, 8, 9, 10, 4], ![0, 23, 14, 3, 4, 5], ![0, 23, 14, 15, 4, 5], ![0, 23, 14, 15, 16, 5], ![0, 23, 20, 9, 4, 5], ![0, 23, 20, 9, 10, 4], ![0, 23, 20, 15, 4, 5], ![0, 23, 20, 15, 16, 5], ![0, 23, 20, 21, 10, 4], ![0, 23, 20, 21, 15, 4]], [
      ⟨⟨![⟨0, 98⟩, ⟨0, 90⟩, ⟨0, 141⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 266844⟩⟩, [0, 12], [1, 2, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 30420⟩⟩, [0, 1, 2, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [3, 4, 5, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 48], [4, 5, 6, 7, 8, 9, 10, 11, 49, 50]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 34, 42, 43, 44, 48, 49, 50, 54, 55, 58], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 32, 33, 35, 36, 37, 38, 39, 40, 41, 45, 46, 47, 51, 52, 53, 56, 57, 59]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 48, 49, 50, 51], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 27000⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [1, 6, 13, 18, 24, 36], [2, 7, 14, 19, 25, 37]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 28⟩, ⟨0, 45⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 74160⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [4, 6, 7, 8, 24, 25, 26, 30, 49, 54], [5, 9, 10, 11, 27, 28, 29, 31, 50, 55]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 49⟩], ⟨0, 37392⟩⟩, [6, 7, 24, 25], [8, 9, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨15888, 0⟩⟩, [8, 9, 26, 27], [10, 11, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 43⟩], ⟨0, 33360⟩⟩, [10, 28, 42], [11, 29, 43]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 50124⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3600⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 51, 52, 53], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 108360⟩⟩, [15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6744⟩⟩, [16, 52], [17, 53]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 63612⟩⟩, [18, 19, 36, 37], [20, 21, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [18, 19, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 54, 55], [22, 23, 34, 35, 40, 41, 42, 43, 44, 45, 46, 47, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 59⟩, ⟨0, 153⟩, ⟨0, 0⟩], ⟨0, 127224⟩⟩, [20, 38], [21, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35154, 0⟩⟩, [20, 21, 38, 39], [22, 23, 40, 41]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [22, 40, 46], [23, 41, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 33744⟩⟩, [24, 25, 26, 27, 28, 29], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨37620, 0⟩⟩, [30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨24258, 0⟩⟩, [30, 31, 32, 33, 34, 35], [42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨4, 0⟩], ⟨456, 0⟩⟩, [32, 56], [33, 57]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 786⟩⟩, [32, 33, 36, 37, 38, 39, 40, 41, 56, 57], [34, 35, 42, 43, 44, 45, 46, 47, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30396⟩⟩, [42, 43], [44, 45]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨39, 0⟩], ⟨32904, 0⟩⟩, [44, 45], [46, 47]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 9, 9, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 12, 12, 12, 4, 4, 4, 4, 4, 4, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 12, 12, 12, 4, 4, 4, 4, 4, 4, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [12, 12, 12, 4, 4, 4, 4, 4, 4, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 4, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [15, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 16, 16, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [16, 16, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [18, 19, 19, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [19, 19, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [20, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 9, 9, 8, 8, 21, 21, 21, 21, 21, 21, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [9, 9, 8, 8, 21, 21, 21, 21, 21, 21, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [8, 10, 10, 21, 21, 21, 21, 21, 21, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [10, 10, 21, 21, 21, 21, 21, 21, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [11, 21, 21, 21, 21, 21, 21, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [21, 21, 21, 21, 21, 21, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [8, 3, 3, 17, 17, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [3, 3, 17, 17, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [25, 26, 26, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [26, 26, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [3, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [6, 16, 16, 17, 17, 26, 26, 26, 26, 26, 26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [16, 16, 17, 17, 26, 26, 26, 26, 26, 26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [18, 19, 19, 26, 26, 26, 26, 26, 26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [19, 19, 26, 26, 26, 26, 26, 26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [20, 26, 26, 26, 26, 26, 26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [26, 26, 26, 26, 26, 26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [11, 27, 27, 3, 3, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [27, 27, 3, 3, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [3, 28, 28, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [28, 28, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [20, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4], [8, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 4, 4, 4, 4, 4, 4], [4, 4, 13, 13, 13, 13, 13, 13], [15, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [8, 3, 3, 17, 17], [3, 3, 17, 17], [25, 26, 26], [26, 26], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0650 w150MassD6Chunk0650_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨14, by decide⟩],
    161390602950985728260060282036118072660614322885869800413741393703622639628822234869734042796255296401751359303056359424⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0366 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4652, 5028, 5212, 6324, 6740, 8044], 10⟩, [⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 8, 9, 5], ![0, 6, 3, 8, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨0, 37620⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨37212, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨35388, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨37212, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨19, by decide⟩],
    161390602950985728260060282036118072660614322885869807150437051376640176211221292544558737001208082931195387369356263424⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0366_fast : w150D6Packet0366.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0366_checked : w150D6Packet0366.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0366_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0366_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0366) 32651735040000000000000 161340775200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0367Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9334, 10140, 10668, 12260, 13480, 16118], 20⟩, [⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 2, 7, 6], ![0, 9, 10, 11, 1, 8], ![0, 9, 10, 11, 12, 8], ![0, 9, 10, 13, 12, 8], ![0, 9, 14, 13, 12, 8], ![0, 15, 1, 2, 3, 4], ![0, 15, 1, 2, 4, 7], ![0, 15, 1, 8, 2, 7], ![0, 15, 16, 1, 3, 4], ![0, 15, 16, 10, 11, 1], ![0, 15, 16, 17, 1, 4], ![0, 15, 16, 17, 11, 1], ![0, 15, 10, 11, 1, 8], ![0, 15, 10, 11, 12, 8], ![0, 15, 10, 13, 12, 8], ![0, 15, 17, 1, 4, 7], ![0, 15, 17, 1, 8, 7], ![0, 15, 17, 11, 1, 8], ![0, 15, 17, 11, 12, 8], ![0, 15, 17, 18, 8, 7], ![0, 15, 17, 18, 12, 8], ![0, 19, 8, 2, 7, 6], ![0, 19, 14, 13, 12, 8], ![0, 19, 15, 8, 2, 7], ![0, 19, 15, 13, 12, 8], ![0, 19, 15, 18, 8, 7], ![0, 19, 15, 18, 12, 8]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨37212, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨30, 0⟩], ⟨1188, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 23856⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4], [5, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨30, 0⟩], ⟨3012, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 228⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨5400, 0⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 53724⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨27276, 0⟩⟩, [4, 5, 6, 7], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 4⟩, ⟨795, 0⟩], ⟨564204, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 4⟩, ⟨795, 0⟩], ⟨533196, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 53⟩], ⟨0, 57048⟩⟩, [8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 92256⟩⟩, [8, 9, 10], [15, 16, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 91344⟩⟩, [8, 9, 10], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17604⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [11], [13, 14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨848, 0⟩], ⟨613500, 0⟩⟩, [11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39900, 0⟩⟩, [11, 12, 13, 14], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨24900, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 799⟩, ⟨64, 0⟩, ⟨0, 803⟩, ⟨1696, 0⟩], ⟨297372, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 799⟩, ⟨0, 799⟩, ⟨64, 0⟩, ⟨0, 803⟩, ⟨1696, 0⟩], ⟨0, 82476⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩], ⟨114600, 0⟩⟩, [15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 235⟩, ⟨20, 0⟩, ⟨0, 269⟩, ⟨530, 0⟩], ⟨76476, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 96816⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨106, 0⟩], ⟨22884, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨188, 0⟩, ⟨188, 0⟩, ⟨86, 0⟩, ⟨290, 0⟩, ⟨2279, 0⟩], ⟨1943364, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [22, 28], [23, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 43836⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 64524⟩⟩, [24], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 199248⟩⟩, [25], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 54180⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 53268⟩⟩, [26], [28, 29]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨76524, 0⟩⟩, [27], [28, 29]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [4, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [10, 11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [16, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [20, 20, 18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [21, 18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [22, 23, 24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15], [23, 24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15], [24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15], [25, 26, 26, 27, 27, 15, 15, 15, 15, 15, 15], [26, 26, 27, 27, 15, 15, 15, 15, 15, 15], [27, 28, 28, 15, 15, 15, 15, 15, 15], [28, 28, 15, 15, 15, 15, 15, 15], [29, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [30, 31, 31, 31, 31], [32, 32, 32, 32], [33, 34, 34], [35, 35], [29], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨7, by decide⟩],
    161390602950985728260060282036118072660614322885869807150437051376640176211265894034955795712189953911281881098961813504⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_misc : w150D6Packet0367Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_vertices01 : sliceAll w150D6Packet0367Packet.geometry.vertices (fastVertexTest w150D6Packet0367Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_vertices02 : sliceAll w150D6Packet0367Packet.geometry.vertices (fastVertexTest w150D6Packet0367Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_vertices03 : sliceAll w150D6Packet0367Packet.geometry.vertices (fastVertexTest w150D6Packet0367Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_vertices04 : sliceAll w150D6Packet0367Packet.geometry.vertices (fastVertexTest w150D6Packet0367Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_vertices05 : sliceAll w150D6Packet0367Packet.geometry.vertices (fastVertexTest w150D6Packet0367Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_vertices_all : sliceLedger w150D6Packet0367Packet.geometry.vertices (fastVertexTest w150D6Packet0367Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0367_vertices01, w150D6Packet0367_vertices02, w150D6Packet0367_vertices03, w150D6Packet0367_vertices04, w150D6Packet0367_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_vertices_all_standard : sliceLedger w150D6Packet0367Packet.geometry.vertices (w150D6Packet0367Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0367_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes01 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes02 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes03 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes04 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes05 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes06 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes07 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes08 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes09 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes10 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes11 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes12 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_planes_all : sliceLedger w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0367_planes01, w150D6Packet0367_planes02, w150D6Packet0367_planes03, w150D6Packet0367_planes04, w150D6Packet0367_planes05, w150D6Packet0367_planes06, w150D6Packet0367_planes07, w150D6Packet0367_planes08, w150D6Packet0367_planes09, w150D6Packet0367_planes10, w150D6Packet0367_planes11, w150D6Packet0367_planes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_pairs01 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_pairs02 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_pairs03 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_pairs04 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_pairs05 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_pairs06 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_pairs07 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_pairs08 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_pairs_all : sliceLedger (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0367_pairs01, w150D6Packet0367_pairs02, w150D6Packet0367_pairs03, w150D6Packet0367_pairs04, w150D6Packet0367_pairs05, w150D6Packet0367_pairs06, w150D6Packet0367_pairs07, w150D6Packet0367_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_volumes01 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_volumes02 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_volumes03 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_volumes04 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_volumes05 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_volumes06 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_volumes07 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_volumes08 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_volumes09 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_volumes10 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_volumes_all : sliceLedger (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0367_volumes01, w150D6Packet0367_volumes02, w150D6Packet0367_volumes03, w150D6Packet0367_volumes04, w150D6Packet0367_volumes05, w150D6Packet0367_volumes06, w150D6Packet0367_volumes07, w150D6Packet0367_volumes08, w150D6Packet0367_volumes09, w150D6Packet0367_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0367 : List (ChamberPacket 5) := [w150D6Packet0367Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_checked : w150D6Packet0367.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0367_misc w150D6Packet0367_vertices_all_standard w150D6Packet0367_planes_all w150D6Packet0367_pairs_all w150D6Packet0367_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0367_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0367) 32651735040000000000000 164364307200 = true := by decide +kernel

end Goldbach.DS7.Finite

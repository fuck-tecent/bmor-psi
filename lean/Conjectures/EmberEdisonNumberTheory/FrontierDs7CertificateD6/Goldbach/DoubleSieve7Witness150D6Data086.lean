import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data042

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data086 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0497Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8264, 9340, 10996, 11936, 12120, 12144], 18⟩, [⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![456, 562, 562, 668, 676, 676], 1⟩, ⟨![456, 564, 564, 668, 672, 676], 1⟩, ⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 7, 8, 9, 10], ![0, 1, 7, 6, 9, 10], ![0, 1, 7, 6, 5, 10], ![0, 1, 11, 12, 4, 5], ![0, 1, 11, 12, 5, 10], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 3, 6, 5], ![0, 1, 11, 6, 9, 10], ![0, 1, 11, 6, 5, 10], ![0, 13, 11, 12, 4, 5], ![0, 13, 11, 12, 5, 10], ![0, 13, 11, 3, 4, 5], ![0, 13, 11, 3, 6, 5], ![0, 13, 11, 6, 9, 10], ![0, 13, 11, 6, 5, 10], ![0, 13, 14, 12, 4, 5], ![0, 13, 14, 12, 5, 10], ![0, 13, 14, 15, 4, 5], ![0, 13, 16, 3, 4, 5], ![0, 13, 16, 3, 6, 5], ![0, 13, 16, 15, 4, 5], ![0, 17, 16, 3, 4, 5], ![0, 17, 16, 3, 6, 5], ![0, 17, 16, 15, 4, 5], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 5], ![0, 17, 2, 7, 6, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7656, 0⟩⟩, [0, 6, 7, 8, 12, 13, 14, 21, 24, 27], [1, 9, 10, 11, 15, 16, 17, 22, 25, 28]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [0, 1, 27, 28], [2, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 15⟩], ⟨0, 39792⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 48⟩, ⟨0, 47⟩], ⟨0, 140784⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨29232, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 29⟩, ⟨0, 27⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 88368⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6312⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 29⟩, ⟨0, 27⟩, ⟨0, 28⟩, ⟨0, 73⟩], ⟨0, 118608⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨10032, 0⟩⟩, [6, 12, 18], [7, 13, 19]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨47, 0⟩, ⟨49, 0⟩, ⟨48, 0⟩, ⟨96, 0⟩], ⟨173712, 0⟩⟩, [6, 7, 12, 13], [8, 9, 14, 15]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨27720, 0⟩⟩, [8, 9, 14, 15], [10, 11, 16, 17]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 92⟩, ⟨0, 88⟩, ⟨0, 90⟩, ⟨0, 180⟩], ⟨0, 344520⟩⟩, [10, 16], [11, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [12, 13, 14, 15, 16, 17, 21, 22, 24, 25], [18, 19, 20, 23, 26]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 60060⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨133812, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 24⟩, ⟨0, 0⟩], ⟨0, 25872⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨92, 0⟩], ⟨165396, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 10, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [10, 10, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 10, 0, 0, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [10, 10, 0, 0, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [0, 11, 11, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [11, 11, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [9, 16, 17, 17, 17, 15, 15, 15, 15, 15, 15], [16, 17, 17, 17, 15, 15, 15, 15, 15, 15], [17, 17, 17, 15, 15, 15, 15, 15, 15], [0, 13, 15, 15, 15, 15, 15, 15], [13, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [0, 13, 18, 18, 18], [13, 18, 18, 18], [18, 18, 18], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨4, by decide⟩],
    161390602950985728260058146049082151751243354460437485830788718976954295789465079873142500333720716220454086765579337728⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_misc : w150D6Packet0497Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_vertices01 : sliceAll w150D6Packet0497Packet.geometry.vertices (fastVertexTest w150D6Packet0497Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_vertices02 : sliceAll w150D6Packet0497Packet.geometry.vertices (fastVertexTest w150D6Packet0497Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_vertices03 : sliceAll w150D6Packet0497Packet.geometry.vertices (fastVertexTest w150D6Packet0497Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_vertices04 : sliceAll w150D6Packet0497Packet.geometry.vertices (fastVertexTest w150D6Packet0497Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_vertices05 : sliceAll w150D6Packet0497Packet.geometry.vertices (fastVertexTest w150D6Packet0497Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_vertices_all : sliceLedger w150D6Packet0497Packet.geometry.vertices (fastVertexTest w150D6Packet0497Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0497_vertices01, w150D6Packet0497_vertices02, w150D6Packet0497_vertices03, w150D6Packet0497_vertices04, w150D6Packet0497_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_vertices_all_standard : sliceLedger w150D6Packet0497Packet.geometry.vertices (w150D6Packet0497Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0497_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_planes01 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_planes02 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_planes03 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_planes04 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_planes05 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_planes06 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_planes07 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 18 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_planes_all : sliceLedger w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0497_planes01, w150D6Packet0497_planes02, w150D6Packet0497_planes03, w150D6Packet0497_planes04, w150D6Packet0497_planes05, w150D6Packet0497_planes06, w150D6Packet0497_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_pairs01 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_pairs02 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_pairs03 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_pairs04 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_pairs05 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_pairs06 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_pairs07 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_pairs08 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_pairs_all : sliceLedger (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0497_pairs01, w150D6Packet0497_pairs02, w150D6Packet0497_pairs03, w150D6Packet0497_pairs04, w150D6Packet0497_pairs05, w150D6Packet0497_pairs06, w150D6Packet0497_pairs07, w150D6Packet0497_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_volumes01 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_volumes02 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_volumes03 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_volumes04 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_volumes05 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_volumes06 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_volumes07 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_volumes08 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_volumes09 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_volumes10 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_volumes_all : sliceLedger (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0497_volumes01, w150D6Packet0497_volumes02, w150D6Packet0497_volumes03, w150D6Packet0497_volumes04, w150D6Packet0497_volumes05, w150D6Packet0497_volumes06, w150D6Packet0497_volumes07, w150D6Packet0497_volumes08, w150D6Packet0497_volumes09, w150D6Packet0497_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0497 : List (ChamberPacket 5) := [w150D6Packet0497Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_checked : w150D6Packet0497.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0497_misc w150D6Packet0497_vertices_all_standard w150D6Packet0497_planes_all w150D6Packet0497_pairs_all w150D6Packet0497_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0497_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0497) 32651735040000000000000 1745971200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0498Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7376, 8272, 9744, 10640, 10768, 10800], 16⟩, [⟨![456, 562, 562, 672, 672, 676], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 562, 562, 668, 676, 676], 1⟩, ⟨![456, 564, 564, 668, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 9, 3, 6], ![0, 1, 8, 9, 10, 6], ![0, 1, 11, 9, 3, 6], ![0, 1, 11, 9, 10, 6], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 3, 6, 5], ![0, 1, 11, 12, 10, 6], ![0, 1, 11, 12, 6, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 4, 5], ![0, 13, 14, 7, 4, 5], ![0, 15, 13, 2, 3, 6], ![0, 15, 8, 2, 3, 6], ![0, 15, 8, 9, 3, 6], ![0, 15, 8, 9, 10, 6]], [
      ⟨⟨![⟨0, 42⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 28⟩, ⟨0, 45⟩], ⟨0, 68208⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨28, 0⟩, ⟨0, 0⟩], ⟨37968, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨16, 0⟩, ⟨0, 1⟩], ⟨10992, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 1, 2, 3, 17], [4, 5, 6, 7, 8, 9, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6060⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 85968⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩, ⟨1, 0⟩], ⟨0, 54384⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [4, 6, 8, 9, 18], [5, 7, 10, 11, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨24120, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩, ⟨0, 48⟩], ⟨0, 87312⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 90⟩, ⟨0, 90⟩], ⟨0, 182520⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨10032, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 126⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 83⟩, ⟨0, 132⟩], ⟨0, 198564⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨126, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨83, 0⟩, ⟨0, 3⟩], ⟨107844, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 126⟩, ⟨0, 132⟩, ⟨0, 43⟩, ⟨0, 129⟩], ⟨0, 260580⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨39036, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨6060, 0⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [3, 3, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 5, 5, 5, 5], [7, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 5, 5, 5, 5], [7, 8, 8, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [8, 8, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [10, 7, 7, 4, 4, 4, 4, 5, 5, 5, 5], [7, 7, 4, 4, 4, 4, 5, 5, 5, 5], [11, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 5, 5, 5, 5], [12, 13, 14, 15, 15, 15, 15], [13, 14, 15, 15, 15, 15], [14, 15, 15, 15, 15], [15, 15, 15, 15], [16, 16, 16], [3, 3], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨10, by decide⟩],
    161390602950985728260058146049082151751243354460437485830788718976954298712468354534948336741051696026792457943853826048⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_misc : w150D6Packet0498Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_vertices01 : sliceAll w150D6Packet0498Packet.geometry.vertices (fastVertexTest w150D6Packet0498Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_vertices02 : sliceAll w150D6Packet0498Packet.geometry.vertices (fastVertexTest w150D6Packet0498Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_vertices03 : sliceAll w150D6Packet0498Packet.geometry.vertices (fastVertexTest w150D6Packet0498Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_vertices04 : sliceAll w150D6Packet0498Packet.geometry.vertices (fastVertexTest w150D6Packet0498Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_vertices_all : sliceLedger w150D6Packet0498Packet.geometry.vertices (fastVertexTest w150D6Packet0498Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0498_vertices01, w150D6Packet0498_vertices02, w150D6Packet0498_vertices03, w150D6Packet0498_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_vertices_all_standard : sliceLedger w150D6Packet0498Packet.geometry.vertices (w150D6Packet0498Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0498_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_planes01 : sliceAll w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_planes02 : sliceAll w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_planes03 : sliceAll w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_planes04 : sliceAll w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_planes05 : sliceAll w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_planes06 : sliceAll w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 15 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_planes_all : sliceLedger w150D6Packet0498Packet.geometry.planes (fun G => G.check w150D6Packet0498Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0498_planes01, w150D6Packet0498_planes02, w150D6Packet0498_planes03, w150D6Packet0498_planes04, w150D6Packet0498_planes05, w150D6Packet0498_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_pairs01 : sliceAll (List.range w150D6Packet0498Packet.geometry.faces.length) w150D6Packet0498Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_pairs02 : sliceAll (List.range w150D6Packet0498Packet.geometry.faces.length) w150D6Packet0498Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_pairs03 : sliceAll (List.range w150D6Packet0498Packet.geometry.faces.length) w150D6Packet0498Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_pairs04 : sliceAll (List.range w150D6Packet0498Packet.geometry.faces.length) w150D6Packet0498Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_pairs05 : sliceAll (List.range w150D6Packet0498Packet.geometry.faces.length) w150D6Packet0498Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_pairs_all : sliceLedger (List.range w150D6Packet0498Packet.geometry.faces.length) w150D6Packet0498Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0498_pairs01, w150D6Packet0498_pairs02, w150D6Packet0498_pairs03, w150D6Packet0498_pairs04, w150D6Packet0498_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_volumes01 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_volumes02 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_volumes03 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_volumes04 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_volumes05 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_volumes06 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_volumes07 : sliceAll (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_volumes_all : sliceLedger (List.finRange w150D6Packet0498Packet.masses.length) (w150D6Packet0498Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0498_volumes01, w150D6Packet0498_volumes02, w150D6Packet0498_volumes03, w150D6Packet0498_volumes04, w150D6Packet0498_volumes05, w150D6Packet0498_volumes06, w150D6Packet0498_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0498 : List (ChamberPacket 5) := [w150D6Packet0498Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_checked : w150D6Packet0498.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0498_misc w150D6Packet0498_vertices_all_standard w150D6Packet0498_planes_all w150D6Packet0498_pairs_all w150D6Packet0498_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0498_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0498) 32651735040000000000000 529689600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0499Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12088, 13388, 15748, 17320, 17512, 17544], 26⟩, [⟨![456, 560, 560, 672, 676, 676], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![456, 562, 562, 672, 672, 676], 1⟩, ⟨![456, 562, 562, 668, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩, ⟨![468, 558, 558, 672, 672, 672], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 4, 8, 7], ![0, 1, 2, 9, 6, 4], ![0, 1, 2, 9, 4, 8], ![0, 1, 10, 9, 6, 4], ![0, 1, 10, 9, 4, 8], ![0, 1, 10, 11, 4, 8], ![0, 1, 11, 12, 5, 7], ![0, 1, 11, 4, 5, 7], ![0, 1, 11, 4, 8, 7], ![0, 13, 1, 2, 8, 7], ![0, 13, 1, 2, 9, 8], ![0, 13, 1, 11, 12, 7], ![0, 13, 1, 11, 8, 7], ![0, 13, 1, 10, 9, 8], ![0, 13, 1, 10, 11, 8], ![0, 13, 14, 1, 2, 7], ![0, 13, 14, 1, 12, 7], ![0, 13, 14, 15, 2, 7], ![0, 13, 14, 15, 16, 7], ![0, 13, 14, 17, 12, 7], ![0, 13, 14, 17, 16, 7], ![0, 13, 18, 2, 8, 7], ![0, 13, 18, 2, 9, 8], ![0, 13, 18, 15, 2, 7], ![0, 13, 18, 15, 16, 7], ![0, 13, 18, 19, 8, 7], ![0, 13, 18, 19, 16, 7], ![0, 13, 20, 11, 12, 7], ![0, 13, 20, 11, 8, 7], ![0, 13, 20, 17, 12, 7], ![0, 13, 20, 17, 16, 7], ![0, 13, 20, 19, 8, 7], ![0, 13, 20, 19, 16, 7], ![0, 20, 11, 12, 5, 7], ![0, 20, 11, 4, 5, 7], ![0, 20, 11, 4, 8, 7], ![0, 20, 17, 12, 5, 7], ![0, 20, 17, 21, 5, 7], ![0, 20, 17, 21, 16, 7], ![0, 20, 22, 4, 5, 7], ![0, 20, 22, 4, 8, 7], ![0, 20, 22, 21, 5, 7], ![0, 20, 22, 21, 16, 7], ![0, 20, 22, 19, 8, 7], ![0, 20, 22, 19, 16, 7], ![0, 13, 14, 21, 23, 15], ![0, 13, 14, 21, 15, 16], ![0, 13, 14, 17, 21, 16], ![0, 13, 22, 21, 23, 15], ![0, 13, 22, 21, 15, 16], ![0, 13, 22, 24, 23, 15], ![0, 13, 22, 24, 18, 15], ![0, 13, 22, 18, 15, 16], ![0, 13, 22, 18, 19, 16], ![0, 13, 20, 17, 21, 16], ![0, 13, 20, 22, 21, 16], ![0, 13, 20, 22, 19, 16], ![0, 25, 10, 9, 6, 4], ![0, 25, 10, 9, 4, 8], ![0, 25, 10, 11, 4, 8], ![0, 25, 13, 10, 9, 8], ![0, 25, 13, 10, 11, 8], ![0, 25, 13, 20, 11, 8], ![0, 25, 13, 20, 19, 8], ![0, 25, 13, 18, 9, 8], ![0, 25, 13, 18, 19, 8], ![0, 25, 20, 11, 4, 8], ![0, 25, 20, 22, 4, 8], ![0, 25, 20, 22, 19, 8], ![0, 25, 13, 22, 24, 18], ![0, 25, 13, 22, 18, 19], ![0, 25, 13, 20, 22, 19]], [
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 20520⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2712, 0⟩⟩, [0, 1, 4, 6, 60], [2, 3, 5, 7, 61]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨56184, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨24, 0⟩, ⟨25, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨116292, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩], ⟨13512, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 60, 61], [8, 9, 10, 11, 62]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 60, 61, 62], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 63, 64, 65, 66, 67, 68]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 60, 61, 62], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 69, 70, 71]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 60, 61, 62], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 72, 73, 74]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨25, 0⟩, ⟨25, 0⟩], ⟨46116, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨50760, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨35664, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 9⟩, ⟨0, 1⟩], ⟨0, 8196⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 84⟩, ⟨0, 43⟩, ⟨0, 41⟩, ⟨0, 70⟩, ⟨0, 84⟩], ⟨0, 189168⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 43⟩, ⟨0, 41⟩, ⟨0, 25⟩, ⟨0, 84⟩], ⟨0, 138408⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 21864⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩], ⟨10128, 0⟩⟩, [12, 13, 16, 18, 20, 21, 24, 25, 26, 27, 28, 29, 63], [14, 15, 17, 19, 22, 23, 30, 31, 32, 33, 34, 35, 64]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨24, 0⟩, ⟨25, 0⟩, ⟨16, 0⟩, ⟨49, 0⟩], ⟨79068, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨16920, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7644⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 22, 30, 31, 32, 63, 64, 65], [20, 21, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 66, 67, 68]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2484, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 63, 64], [22, 23, 30, 31, 32, 33, 34, 35, 65, 66]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1356, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 63, 64, 65, 66, 67, 68], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 69, 70, 71]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 444⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 63, 64, 65, 66, 67, 68], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 72, 73, 74]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨25, 0⟩], ⟨17916, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 43⟩, ⟨0, 41⟩, ⟨0, 43⟩, ⟨0, 84⟩], ⟨0, 158712⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 1956⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 44⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 131580⟩⟩, [18, 19, 20, 21, 22, 23, 48, 49, 50], [24, 25, 26, 27, 28, 29, 51, 52, 53, 54, 55, 56]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 15⟩, ⟨45, 0⟩], ⟨20340, 0⟩⟩, [18, 19, 20, 21, 22, 23], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨0, 2676⟩⟩, [20, 24, 25, 26, 67], [21, 27, 28, 29, 68]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨147, 0⟩, ⟨159, 0⟩, ⟨98, 0⟩, ⟨153, 0⟩], ⟨346116, 0⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 96108⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨3, 0⟩, ⟨9, 0⟩, ⟨0, 41⟩, ⟨147, 0⟩], ⟨81276, 0⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 57⟩], ⟨0, 90756⟩⟩, [28, 34], [29, 35]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 43⟩, ⟨0, 41⟩, ⟨0, 43⟩, ⟨0, 36⟩], ⟨0, 118968⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩, ⟨0, 6⟩], ⟨11952, 0⟩⟩, [30, 31], [32, 33]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 40⟩, ⟨0, 38⟩, ⟨0, 41⟩, ⟨0, 33⟩], ⟨0, 111324⟩⟩, [32, 33], [34, 35]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨0, 129⟩, ⟨0, 123⟩, ⟨0, 124⟩, ⟨0, 123⟩], ⟨0, 363684⟩⟩, [36], [37, 38]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨26, 0⟩, ⟨39, 0⟩], ⟨61620, 0⟩⟩, [36, 37, 38], [39, 40, 41]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 7⟩, ⟨0, 6⟩], ⟨0, 21576⟩⟩, [36, 37, 38, 39, 69], [40, 41, 42, 43, 44, 45, 46, 47, 70, 71]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 69, 70, 71], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 72, 73, 74]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩], ⟨19848, 0⟩⟩, [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨0, 129⟩, ⟨0, 123⟩, ⟨0, 79⟩, ⟨0, 258⟩], ⟨0, 424704⟩⟩, [37, 42], [38, 43]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 40⟩, ⟨0, 38⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 114036⟩⟩, [39, 40, 41], [42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 5⟩, ⟨0, 12⟩], ⟨0, 24288⟩⟩, [40, 42, 43, 44, 70], [41, 45, 46, 47, 71]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 147⟩, ⟨0, 159⟩, ⟨0, 67⟩, ⟨0, 24⟩], ⟨0, 243552⟩⟩, [42, 43], [44, 45]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 120⟩, ⟨0, 114⟩, ⟨0, 74⟩, ⟨0, 246⟩], ⟨0, 400416⟩⟩, [44, 45], [46, 47]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 19⟩, ⟨0, 0⟩], ⟨0, 64992⟩⟩, [46], [47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨660, 0⟩⟩, [48, 51, 53, 54, 72], [49, 52, 55, 56, 73]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨11460, 0⟩⟩, [48, 49, 51, 52, 53, 54, 55, 56, 72, 73], [50, 57, 58, 59, 74]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨44, 0⟩, ⟨46, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨40320, 0⟩⟩, [48, 49, 50], [57, 58, 59]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨25, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨29016, 0⟩⟩, [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59], [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 138⟩, ⟨0, 132⟩, ⟨0, 92⟩, ⟨0, 135⟩], ⟨0, 365844⟩⟩, [51, 52], [53, 54]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 45⟩, ⟨0, 88⟩], ⟨0, 112488⟩⟩, [51, 52], [55, 56]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 111168⟩⟩, [53], [54]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨273, 0⟩, ⟨279, 0⟩, ⟨0, 41⟩, ⟨0, 123⟩], ⟨201156, 0⟩⟩, [55], [56]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 34⟩, ⟨0, 32⟩, ⟨0, 41⟩, ⟨0, 39⟩], ⟨0, 108660⟩⟩, [57], [58, 59]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨0, 41⟩, ⟨0, 82⟩], ⟨0, 89568⟩⟩, [58], [59]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 6⟩], ⟨0, 10128⟩⟩, [65, 66], [67, 68]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 4, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [4, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [14, 15, 15, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [15, 15, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [23, 24, 24, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [24, 24, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [15, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [15, 18, 18, 19, 19, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [18, 18, 19, 19, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [27, 15, 15, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [15, 15, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [18, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [28, 29, 29, 27, 27, 15, 15, 15, 15, 15, 15, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [29, 29, 27, 27, 15, 15, 15, 15, 15, 15, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [27, 30, 30, 15, 15, 15, 15, 15, 15, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [30, 30, 15, 15, 15, 15, 15, 15, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [31, 15, 15, 15, 15, 15, 15, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [15, 15, 15, 15, 15, 15, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [32, 33, 33, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [33, 33, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [18, 34, 34, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [34, 34, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [31, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [35, 35, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [40, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [37, 37, 41, 41, 41, 41, 41, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [42, 41, 41, 41, 41, 41, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [41, 41, 41, 41, 41, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [40, 43, 43, 42, 42, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [43, 43, 42, 42, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [42, 44, 44, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [44, 44, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [45, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [46, 47, 25, 25, 25, 25, 25, 25, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49], [47, 25, 25, 25, 25, 25, 25, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49], [25, 25, 25, 25, 25, 25, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49], [46, 50, 50, 51, 51, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49], [50, 50, 51, 51, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49], [52, 46, 46, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49], [46, 46, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49], [53, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49], [47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49], [54, 54, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49], [55, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49], [49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49], [1, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7], [4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7], [5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7], [15, 19, 19, 18, 18, 20, 20, 20, 21, 21, 21], [19, 19, 18, 18, 20, 20, 20, 21, 21, 21], [18, 56, 56, 20, 20, 20, 21, 21, 21], [56, 56, 20, 20, 20, 21, 21, 21], [27, 20, 20, 20, 21, 21, 21], [20, 20, 20, 21, 21, 21], [37, 37, 38, 38, 38], [42, 38, 38, 38], [38, 38, 38], [46, 47], [47], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0838 w150MassD6Chunk0838_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0839 w150MassD6Chunk0839_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0840 w150MassD6Chunk0840_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0841 w150MassD6Chunk0841_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0842 w150MassD6Chunk0842_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0842 w150MassD6Chunk0842_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0842 w150MassD6Chunk0842_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0842 w150MassD6Chunk0842_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0842 w150MassD6Chunk0842_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0842 w150MassD6Chunk0842_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0842 w150MassD6Chunk0842_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0842 w150MassD6Chunk0842_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0842 w150MassD6Chunk0842_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0842 w150MassD6Chunk0842_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0842 w150MassD6Chunk0842_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0842 w150MassD6Chunk0842_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨3, by decide⟩],
    161390602950985728260058146049082151751243354460437485830788718976954298711754730688595356958978878070596385562750353408⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0500 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5528, 5656, 7892, 7948, 8080, 8096], 12⟩, [⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 8, 3, 4], ![0, 1, 2, 9, 8, 4], ![0, 1, 2, 9, 7, 4], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 6, 5], ![0, 10, 11, 1, 6, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 7656⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [0, 1, 3], [2, 4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨8316, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2004⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [1, 1, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [0, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨13, by decide⟩],
    161390602950985728260058146049082151751243354460434034957615323695060578411533941360416274779234631027176505503467438080⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0500_fast : w150D6Packet0500.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0500_checked : w150D6Packet0500.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0500_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0500_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0500) 32651735040000000000000 60364800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0501 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6016, 6100, 8536, 8624, 8748, 8776], 13⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 7, 5, 8], ![0, 1, 2, 4, 9, 8], ![0, 1, 2, 4, 5, 8], ![0, 10, 11, 7, 5, 8], ![0, 10, 1, 6, 3, 5], ![0, 10, 1, 6, 7, 5], ![0, 10, 1, 7, 5, 8], ![0, 12, 10, 1, 6, 3]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2712, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6060⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4, 5], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2004⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨6, 0⟩, ⟨9, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩], ⟨15468, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4080⟩⟩, [6, 7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨48, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 12⟩], ⟨0, 26268⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 3], [4, 1, 1, 1, 2, 2, 2, 2, 3], [1, 1, 1, 2, 2, 2, 2, 3], [5, 5, 2, 2, 2, 2, 3], [6, 2, 2, 2, 2, 3], [2, 2, 2, 2, 3], [7, 7, 7, 8], [9, 10, 8], [10, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨24, by decide⟩],
    161390602950985728260058146049082151751243354460434034957615323695060581334537216022222111186565610833514876681741926400⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0501_fast : w150D6Packet0501.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0501_checked : w150D6Packet0501.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0501_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0501_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0501) 32651735040000000000000 28569600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0502Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9288, 9348, 13080, 13320, 13468, 13496], 20⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 6, 5], ![0, 10, 2, 3, 11, 4], ![0, 10, 12, 3, 4, 5], ![0, 10, 12, 3, 6, 5], ![0, 10, 12, 3, 11, 4], ![0, 10, 12, 3, 13, 6], ![0, 14, 8, 3, 4, 5], ![0, 14, 8, 3, 6, 5], ![0, 14, 8, 9, 4, 5], ![0, 14, 12, 3, 4, 5], ![0, 14, 12, 3, 6, 5], ![0, 14, 12, 3, 11, 4], ![0, 14, 12, 3, 13, 6], ![0, 14, 15, 9, 4, 5], ![0, 14, 15, 12, 4, 5], ![0, 14, 15, 12, 11, 4], ![0, 14, 15, 16, 9, 5], ![0, 14, 15, 16, 12, 5], ![0, 14, 17, 8, 6, 5], ![0, 14, 17, 8, 9, 5], ![0, 14, 17, 12, 6, 5], ![0, 14, 17, 12, 13, 6], ![0, 14, 17, 16, 9, 5], ![0, 14, 17, 16, 12, 5], ![0, 14, 17, 8, 16, 9], ![0, 14, 17, 8, 18, 16], ![0, 17, 1, 7, 6, 5], ![0, 17, 1, 8, 6, 5], ![0, 17, 1, 8, 9, 5], ![0, 17, 10, 7, 6, 5], ![0, 17, 10, 12, 6, 5], ![0, 17, 10, 12, 13, 6], ![0, 17, 19, 1, 7, 5], ![0, 17, 19, 1, 9, 5], ![0, 17, 19, 10, 7, 5], ![0, 17, 19, 10, 12, 5], ![0, 17, 19, 16, 9, 5], ![0, 17, 19, 16, 12, 5], ![0, 17, 19, 1, 8, 9], ![0, 17, 19, 8, 16, 9], ![0, 17, 19, 8, 18, 16]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7200, 0⟩⟩, [0, 3, 14, 17, 19], [1, 4, 15, 18, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 13284⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [0, 1, 2, 3, 4, 5, 14, 15, 16], [6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 8112⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2, 3, 4, 5], [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 8⟩], ⟨0, 15972⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨10140, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨8796, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5172⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13], [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5172⟩⟩, [9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [10, 12], [11, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [10, 11], [13]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 5⟩, ⟨0, 18⟩], ⟨0, 31692⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 6⟩], ⟨0, 10128⟩⟩, [14, 15, 16, 26, 27, 40, 41, 42], [21, 22, 23, 24, 25, 30, 31, 43, 44, 45]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩], ⟨11508, 0⟩⟩, [14, 15, 16], [26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6540, 0⟩⟩, [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 5880⟩⟩, [17, 18], [19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7860, 0⟩⟩, [17, 18], [20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 7188⟩⟩, [17, 18, 19, 20], [21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨7224, 0⟩⟩, [17, 18, 19, 20], [26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1308, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨1380, 0⟩⟩, [21], [24, 25]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨7212, 0⟩⟩, [21, 22, 23, 24, 25], [26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1308, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨12, 0⟩⟩, [22, 23, 28, 29, 37, 38, 39], [24, 25, 30, 31, 40, 41, 42, 43, 44, 45]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨1344, 0⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 10092⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 6⟩], ⟨0, 10164⟩⟩, [26, 27, 37], [28, 29, 38, 39]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩], ⟨11508, 0⟩⟩, [26, 27], [32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨636, 0⟩⟩, [28, 38], [29, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3612, 0⟩⟩, [28, 29], [32, 33]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨0, 12⟩], ⟨0, 20292⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨7212, 0⟩⟩, [30, 31], [32, 33]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨10, 0⟩, ⟨12, 0⟩], ⟨22308, 0⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 9⟩, ⟨0, 4⟩, ⟨0, 7⟩, ⟨0, 6⟩], ⟨0, 15996⟩⟩, [34], [35, 36]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 3624⟩⟩, [34, 35, 36], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨0, 3588⟩⟩, [34, 35, 36], [40, 41, 42, 43, 44, 45]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 1572⟩⟩, [34, 35, 36], [46, 47, 48]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 5⟩, ⟨0, 12⟩], ⟨0, 23172⟩⟩, [35], [36]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [37, 38, 39], [46, 47, 48]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6528⟩⟩, [40, 42, 43], [41, 44, 45]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3600⟩⟩, [40, 41], [42, 43]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [40, 41, 42, 43, 44, 45], [46, 47, 48]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨0, 672⟩⟩, [44], [45]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 8112⟩⟩, [46], [47, 48]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [47], [48]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 6, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 9, 4, 4, 4, 4, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [8, 9, 4, 4, 4, 4, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [9, 4, 4, 4, 4, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 14, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [14, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [0, 16, 3, 3, 3, 3, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [16, 3, 3, 3, 3, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [3, 3, 3, 3, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [0, 20, 21, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 21, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [0, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [24, 24, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [27, 28, 28, 26, 26, 26, 26, 26, 26, 26, 26, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [28, 28, 26, 26, 26, 26, 26, 26, 26, 26, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [29, 26, 26, 26, 26, 26, 26, 26, 26, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [26, 26, 26, 26, 26, 26, 26, 26, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [30, 31, 31, 17, 17, 32, 32, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [31, 31, 17, 17, 32, 32, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [33, 28, 28, 34, 34, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [28, 28, 34, 34, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [35, 36, 36, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [36, 36, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [37, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [38, 38, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 41], [42, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 41], [39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 41], [31, 31, 28, 28, 28, 28, 28, 28, 43, 43, 43], [33, 28, 28, 28, 28, 28, 28, 43, 43, 43], [28, 28, 28, 28, 28, 28, 43, 43, 43], [44, 45, 45, 17, 17, 46, 46, 46], [45, 45, 17, 17, 46, 46, 46], [17, 44, 44, 46, 46, 46], [44, 44, 46, 46, 46], [47, 46, 46, 46], [46, 46, 46], [48, 48], [49], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨10, by decide⟩],
    161390602950985728260058146049082151751243354460434034957615323695060581333823592175869131404492792877318804300638453760⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_misc : w150D6Packet0502Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_vertices01 : sliceAll w150D6Packet0502Packet.geometry.vertices (fastVertexTest w150D6Packet0502Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_vertices02 : sliceAll w150D6Packet0502Packet.geometry.vertices (fastVertexTest w150D6Packet0502Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_vertices03 : sliceAll w150D6Packet0502Packet.geometry.vertices (fastVertexTest w150D6Packet0502Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_vertices04 : sliceAll w150D6Packet0502Packet.geometry.vertices (fastVertexTest w150D6Packet0502Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_vertices05 : sliceAll w150D6Packet0502Packet.geometry.vertices (fastVertexTest w150D6Packet0502Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_vertices_all : sliceLedger w150D6Packet0502Packet.geometry.vertices (fastVertexTest w150D6Packet0502Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0502_vertices01, w150D6Packet0502_vertices02, w150D6Packet0502_vertices03, w150D6Packet0502_vertices04, w150D6Packet0502_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_vertices_all_standard : sliceLedger w150D6Packet0502Packet.geometry.vertices (w150D6Packet0502Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0502_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes01 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes02 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes03 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes04 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes05 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes06 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes07 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes08 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes09 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes10 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes11 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes12 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes13 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes14 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes15 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes16 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes17 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 48 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_planes_all : sliceLedger w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0502_planes01, w150D6Packet0502_planes02, w150D6Packet0502_planes03, w150D6Packet0502_planes04, w150D6Packet0502_planes05, w150D6Packet0502_planes06, w150D6Packet0502_planes07, w150D6Packet0502_planes08, w150D6Packet0502_planes09, w150D6Packet0502_planes10, w150D6Packet0502_planes11, w150D6Packet0502_planes12, w150D6Packet0502_planes13, w150D6Packet0502_planes14, w150D6Packet0502_planes15, w150D6Packet0502_planes16, w150D6Packet0502_planes17] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs01 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs02 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs03 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs04 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs05 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs06 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs07 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs08 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs09 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs10 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs11 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs12 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs13 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 48 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_pairs_all : sliceLedger (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0502_pairs01, w150D6Packet0502_pairs02, w150D6Packet0502_pairs03, w150D6Packet0502_pairs04, w150D6Packet0502_pairs05, w150D6Packet0502_pairs06, w150D6Packet0502_pairs07, w150D6Packet0502_pairs08, w150D6Packet0502_pairs09, w150D6Packet0502_pairs10, w150D6Packet0502_pairs11, w150D6Packet0502_pairs12, w150D6Packet0502_pairs13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes01 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes02 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes03 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes04 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes05 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes06 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes07 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes08 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes09 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes10 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes11 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes12 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes13 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes14 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes15 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes16 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes17 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volumes_all : sliceLedger (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0502_volumes01, w150D6Packet0502_volumes02, w150D6Packet0502_volumes03, w150D6Packet0502_volumes04, w150D6Packet0502_volumes05, w150D6Packet0502_volumes06, w150D6Packet0502_volumes07, w150D6Packet0502_volumes08, w150D6Packet0502_volumes09, w150D6Packet0502_volumes10, w150D6Packet0502_volumes11, w150D6Packet0502_volumes12, w150D6Packet0502_volumes13, w150D6Packet0502_volumes14, w150D6Packet0502_volumes15, w150D6Packet0502_volumes16, w150D6Packet0502_volumes17] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0502 : List (ChamberPacket 5) := [w150D6Packet0502Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_checked : w150D6Packet0502.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0502_misc w150D6Packet0502_vertices_all_standard w150D6Packet0502_planes_all w150D6Packet0502_pairs_all w150D6Packet0502_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0502_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0502) 32651735040000000000000 183859200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0503 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2794, 2798, 3956, 3964, 4036, 4052], 6⟩, [⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨11, by decide⟩],
    161390602950985728260058146049082151751243354460434034957615323695060581334581817512619169897547481813601370411347476480⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0503_fast : w150D6Packet0503.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0503_checked : w150D6Packet0503.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0503_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0503_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0503) 32651735040000000000000 230400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0504Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11024, 11942, 13618, 15920, 16176, 17720], 24⟩, [⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 668, 676, 684], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![456, 507, 507, 668, 676, 786], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 3, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 3, 4, 10, 11], ![0, 1, 3, 4, 5, 11], ![0, 1, 3, 12, 10, 11], ![0, 1, 3, 12, 13, 10], ![0, 1, 3, 6, 4, 10], ![0, 1, 3, 6, 13, 10], ![0, 1, 9, 3, 5, 11], ![0, 1, 9, 3, 12, 11], ![0, 1, 9, 8, 5, 11], ![0, 1, 9, 8, 11, 14], ![0, 1, 9, 15, 12, 11], ![0, 1, 9, 15, 11, 14], ![0, 1, 16, 7, 4, 5], ![0, 1, 16, 7, 8, 5], ![0, 1, 16, 4, 10, 11], ![0, 1, 16, 4, 5, 11], ![0, 1, 16, 8, 5, 11], ![0, 1, 16, 8, 11, 14], ![0, 17, 3, 4, 10, 11], ![0, 17, 3, 4, 5, 11], ![0, 17, 3, 12, 10, 11], ![0, 17, 3, 12, 13, 10], ![0, 17, 3, 6, 4, 10], ![0, 17, 3, 6, 13, 10], ![0, 17, 18, 3, 4, 5], ![0, 17, 18, 3, 6, 4], ![0, 17, 18, 19, 4, 5], ![0, 17, 20, 4, 10, 11], ![0, 17, 20, 4, 5, 11], ![0, 17, 20, 19, 4, 5], ![0, 20, 16, 7, 4, 5], ![0, 20, 16, 7, 8, 5], ![0, 20, 16, 4, 10, 11], ![0, 20, 16, 4, 5, 11], ![0, 20, 16, 8, 5, 11], ![0, 20, 16, 8, 11, 14], ![0, 20, 21, 16, 7, 8], ![0, 20, 21, 16, 8, 14], ![0, 20, 21, 22, 7, 8], ![0, 20, 22, 7, 4, 5], ![0, 20, 22, 7, 8, 5], ![0, 20, 22, 19, 4, 5], ![0, 23, 2, 3, 4, 5], ![0, 23, 2, 3, 6, 4], ![0, 23, 2, 7, 4, 5], ![0, 23, 2, 7, 8, 5], ![0, 23, 2, 9, 3, 5], ![0, 23, 2, 9, 8, 5], ![0, 23, 22, 7, 4, 5], ![0, 23, 22, 7, 8, 5], ![0, 23, 22, 19, 4, 5], ![0, 23, 18, 3, 4, 5], ![0, 23, 18, 3, 6, 4], ![0, 23, 18, 19, 4, 5]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨98, 0⟩], ⟨34032, 0⟩⟩, [0, 6, 7, 8, 48], [1, 9, 10, 11, 49]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩], ⟨0, 27732⟩⟩, [0, 1, 6, 7, 8, 9, 10, 11, 48, 49], [2, 3, 18, 19, 20, 21, 22, 23, 50, 51]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [0, 1, 2, 6, 7, 8, 9, 10, 11, 18, 20, 21, 48, 49, 50, 54], [3, 4, 5, 12, 13, 14, 15, 16, 17, 19, 22, 23, 51, 52, 53, 55]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨22980, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 3, 4, 5, 30, 31, 32], [18, 19, 20, 21, 22, 23, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 48, 49, 50, 51, 52, 53, 54, 55], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 23856⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 48, 49, 50, 51, 52, 53], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 54, 55, 56]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨12636, 0⟩⟩, [2, 3, 50, 51], [4, 5, 52, 53]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [4, 12, 13, 16, 52], [5, 14, 15, 17, 53]⟩,
      ⟨⟨![⟨2569, 0⟩, ⟨0, 8⟩, ⟨180, 0⟩, ⟨86, 0⟩, ⟨0, 6901⟩], ⟨0, 3321012⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 172⟩, ⟨8, 0⟩, ⟨0, 180⟩, ⟨0, 86⟩, ⟨2107, 0⟩], ⟨1192476, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 19608⟩⟩, [8, 9, 26, 27], [10, 11, 28, 29]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨49, 0⟩], ⟨26820, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨525, 0⟩, ⟨8, 0⟩, ⟨0, 180⟩, ⟨0, 86⟩, ⟨713, 0⟩], ⟨573540, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 26⟩], ⟨0, 11544⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 12636⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 71⟩], ⟨0, 37500⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨169, 0⟩, ⟨4, 0⟩, ⟨0, 56⟩, ⟨0, 26⟩, ⟨195, 0⟩], ⟨164268, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨32904, 0⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17808, 0⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 45288⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 28⟩], ⟨0, 12432⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 1849⟩, ⟨0, 16⟩, ⟨360, 0⟩, ⟨0, 6815⟩, ⟨172, 0⟩], ⟨0, 5048988⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨1849, 0⟩, ⟨16, 0⟩, ⟨0, 360⟩, ⟨2021, 0⟩, ⟨0, 172⟩], ⟨1884948, 0⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨0, 4⟩], ⟨22404, 0⟩⟩, [24, 25, 26, 30, 57], [27, 28, 29, 31, 58]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 64524⟩⟩, [24, 25, 26, 27, 28, 29], [30, 31, 32]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 43836⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 57, 58], [32, 33, 34, 35, 59]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 27276⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨0, 37620⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨47, 0⟩, ⟨0, 4⟩], ⟨42012, 0⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 33660⟩⟩, [33], [34]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 54180⟩⟩, [33, 34], [35]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 45⟩], ⟨0, 37176⟩⟩, [36, 38, 39], [37, 40, 41]⟩,
      ⟨⟨![⟨191, 0⟩, ⟨0, 24⟩, ⟨0, 44⟩, ⟨255, 0⟩, ⟨765, 0⟩], ⟨734592, 0⟩⟩, [36, 37], [38, 39]⟩,
      ⟨⟨![⟨641, 0⟩, ⟨0, 4⟩, ⟨0, 64⟩, ⟨255, 0⟩, ⟨765, 0⟩], ⟨939792, 0⟩⟩, [36, 37], [40, 41]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 45⟩], ⟨0, 44016⟩⟩, [36, 37, 38, 39, 40, 41], [42, 43, 44]⟩,
      ⟨⟨![⟨0, 641⟩, ⟨4, 0⟩, ⟨64, 0⟩, ⟨0, 765⟩, ⟨0, 765⟩], ⟨0, 1276392⟩⟩, [36, 37, 38, 39, 40, 41], [45, 46, 47]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨24, 0⟩, ⟨44, 0⟩, ⟨0, 255⟩, ⟨0, 765⟩], ⟨0, 631992⟩⟩, [38], [39]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨43, 0⟩, ⟨13, 0⟩, ⟨0, 210⟩, ⟨0, 630⟩], ⟨0, 520464⟩⟩, [40], [41]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6384, 0⟩⟩, [42], [43]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17604⟩⟩, [42, 43], [44]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨26412, 0⟩⟩, [42, 43, 44], [45, 46, 47]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 90⟩], ⟨0, 31392⟩⟩, [45], [46]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨90, 0⟩], ⟨372, 0⟩⟩, [45, 46], [47]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨27276, 0⟩⟩, [54, 55, 56], [57, 58, 59]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [2, 9, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 12, 12, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [12, 12, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [0, 13, 13, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [13, 13, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [14, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 10, 10, 16, 16, 17, 17, 17, 17, 17, 17, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 16, 16, 17, 17, 17, 17, 17, 17, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [18, 19, 19, 17, 17, 17, 17, 17, 17, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [19, 19, 17, 17, 17, 17, 17, 17, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 17, 17, 17, 17, 17, 17, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [17, 17, 17, 17, 17, 17, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [2, 20, 20, 21, 21, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [20, 20, 21, 21, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [22, 2, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [2, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [23, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [26, 13, 13, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [13, 13, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [31, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [26, 28, 5, 5, 5, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [28, 5, 5, 5, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [5, 5, 5, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [32, 33, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [33, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], [34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [40, 34, 34, 37, 37, 37, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [34, 34, 37, 37, 37, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [41, 37, 37, 37, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [37, 37, 37, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [42, 43, 44, 44, 44, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [43, 44, 44, 44, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [44, 44, 44, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [45, 46, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [46, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39], [0, 1, 1, 2, 2, 7, 7, 7, 6, 6, 6], [1, 1, 2, 2, 7, 7, 7, 6, 6, 6], [2, 9, 9, 7, 7, 7, 6, 6, 6], [9, 9, 7, 7, 7, 6, 6, 6], [10, 7, 7, 7, 6, 6, 6], [7, 7, 7, 6, 6, 6], [2, 6, 47, 47, 47], [6, 47, 47, 47], [47, 47, 47], [26, 28], [28], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0845 w150MassD6Chunk0845_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0845 w150MassD6Chunk0845_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0845 w150MassD6Chunk0845_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0845 w150MassD6Chunk0845_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0845 w150MassD6Chunk0845_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0845 w150MassD6Chunk0845_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0845 w150MassD6Chunk0845_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0845 w150MassD6Chunk0845_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0845 w150MassD6Chunk0845_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0845 w150MassD6Chunk0845_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0845 w150MassD6Chunk0845_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0845 w150MassD6Chunk0845_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0846 w150MassD6Chunk0846_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0846 w150MassD6Chunk0846_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0846 w150MassD6Chunk0846_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0846 w150MassD6Chunk0846_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0846 w150MassD6Chunk0846_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0846 w150MassD6Chunk0846_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0846 w150MassD6Chunk0846_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0846 w150MassD6Chunk0846_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0846 w150MassD6Chunk0846_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0846 w150MassD6Chunk0846_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0846 w150MassD6Chunk0846_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0847 w150MassD6Chunk0847_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0847 w150MassD6Chunk0847_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0847 w150MassD6Chunk0847_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0847 w150MassD6Chunk0847_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0847 w150MassD6Chunk0847_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0847 w150MassD6Chunk0847_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0847 w150MassD6Chunk0847_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0847 w150MassD6Chunk0847_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0847 w150MassD6Chunk0847_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0847 w150MassD6Chunk0847_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0847 w150MassD6Chunk0847_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0848 w150MassD6Chunk0848_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0848 w150MassD6Chunk0848_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0848 w150MassD6Chunk0848_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0848 w150MassD6Chunk0848_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0848 w150MassD6Chunk0848_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0848 w150MassD6Chunk0848_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0848 w150MassD6Chunk0848_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0848 w150MassD6Chunk0848_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0848 w150MassD6Chunk0848_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0848 w150MassD6Chunk0848_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0848 w150MassD6Chunk0848_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0849 w150MassD6Chunk0849_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0849 w150MassD6Chunk0849_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0849 w150MassD6Chunk0849_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0849 w150MassD6Chunk0849_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0849 w150MassD6Chunk0849_checked ⟨4, by decide⟩],
    161390602950985728260058146049082151750769070062921661113893776215137019044775828589710930497187563722419014869616427008⟩

end Goldbach.DS7.Finite

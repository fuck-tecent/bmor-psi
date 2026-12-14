import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data035
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data036

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data075 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0341Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8814, 9600, 10716, 11322, 12132, 12216], 18⟩, [⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 3, 8, 4, 5], ![0, 1, 3, 8, 9, 4], ![0, 1, 3, 10, 11, 8], ![0, 1, 3, 10, 8, 9], ![0, 1, 3, 11, 6, 5], ![0, 1, 3, 11, 8, 5], ![0, 1, 12, 7, 6, 5], ![0, 1, 12, 11, 6, 5], ![0, 1, 12, 11, 8, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 6, 5], ![0, 13, 14, 2, 3, 6], ![0, 13, 14, 2, 7, 6], ![0, 13, 14, 15, 2, 7], ![0, 16, 17, 1, 2, 7], ![0, 16, 17, 1, 12, 7], ![0, 16, 17, 15, 2, 7], ![0, 16, 14, 2, 3, 6], ![0, 16, 14, 2, 7, 6], ![0, 16, 14, 15, 2, 7], ![0, 16, 1, 2, 3, 6], ![0, 16, 1, 2, 7, 6], ![0, 16, 1, 3, 10, 11], ![0, 16, 1, 3, 11, 6], ![0, 16, 1, 12, 7, 6], ![0, 16, 1, 12, 11, 6]], [
      ⟨⟨![⟨48, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨44, 0⟩, ⟨47, 0⟩], ⟨138168, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨44, 0⟩, ⟨47, 0⟩], ⟨138168, 0⟩⟩, [0, 1, 24], [2, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨4, 0⟩, ⟨49, 0⟩], ⟨0, 19704⟩⟩, [0, 1, 2, 24, 25], [3, 4, 5, 6, 7, 8, 26, 27]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2468, 0⟩⟩, [0, 1, 2, 18, 24, 25], [9, 10, 11, 19, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19], [12, 13, 14, 15, 16, 17, 20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨89064, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨49, 0⟩], ⟨0, 74388⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨48, 0⟩], ⟨32448, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨1176, 0⟩, ⟨1127, 0⟩, ⟨1225, 0⟩, ⟨1080, 0⟩, ⟨1176, 0⟩], ⟨3375264, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩], ⟨140636, 0⟩⟩, [3, 4, 5, 6, 7, 8, 26, 27], [9, 10, 11, 28, 29]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 45⟩, ⟨0, 47⟩], ⟨0, 139284⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨0, 49⟩], ⟨74388, 0⟩⟩, [5, 6, 26], [7, 8, 27]⟩,
      ⟨⟨![⟨0, 2352⟩, ⟨0, 4459⟩, ⟨0, 4655⟩, ⟨0, 1980⟩, ⟨0, 147⟩], ⟨0, 7637208⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨41, 0⟩], ⟨0, 29576⟩⟩, [9, 28], [10, 11, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨41, 0⟩], ⟨0, 29576⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨22, 0⟩, ⟨24, 0⟩], ⟨68856, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩], ⟨34428, 0⟩⟩, [12, 13, 15, 21], [14, 16, 22]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨24, 0⟩], ⟨44304, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨33816, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩], ⟨22152, 0⟩⟩, [15, 16, 21, 22], [17, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 33816⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 89064⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 13, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [15, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [16, 19, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [3, 4, 20, 20, 20, 21, 21, 21, 21, 21, 21], [4, 20, 20, 20, 21, 21, 21, 21, 21, 21], [20, 20, 20, 21, 21, 21, 21, 21, 21], [16, 19, 22, 22, 22, 22, 22, 22], [19, 22, 22, 22, 22, 22, 22], [22, 22, 22, 22, 22, 22], [1, 2, 2, 3, 3], [2, 2, 3, 3], [11, 9, 9], [9, 9], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨7, by decide⟩],
    161390602950985728260060282036118072660851465084627608246448374926881066771668033057559858803140878596907697548661096448⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_misc : w150D6Packet0341Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_vertices01 : sliceAll w150D6Packet0341Packet.geometry.vertices (fastVertexTest w150D6Packet0341Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_vertices02 : sliceAll w150D6Packet0341Packet.geometry.vertices (fastVertexTest w150D6Packet0341Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_vertices03 : sliceAll w150D6Packet0341Packet.geometry.vertices (fastVertexTest w150D6Packet0341Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_vertices04 : sliceAll w150D6Packet0341Packet.geometry.vertices (fastVertexTest w150D6Packet0341Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_vertices05 : sliceAll w150D6Packet0341Packet.geometry.vertices (fastVertexTest w150D6Packet0341Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_vertices_all : sliceLedger w150D6Packet0341Packet.geometry.vertices (fastVertexTest w150D6Packet0341Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0341_vertices01, w150D6Packet0341_vertices02, w150D6Packet0341_vertices03, w150D6Packet0341_vertices04, w150D6Packet0341_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_vertices_all_standard : sliceLedger w150D6Packet0341Packet.geometry.vertices (w150D6Packet0341Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0341_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_planes01 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_planes02 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_planes03 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_planes04 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_planes05 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_planes06 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_planes07 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_planes08 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 21 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_planes_all : sliceLedger w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0341_planes01, w150D6Packet0341_planes02, w150D6Packet0341_planes03, w150D6Packet0341_planes04, w150D6Packet0341_planes05, w150D6Packet0341_planes06, w150D6Packet0341_planes07, w150D6Packet0341_planes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_pairs01 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_pairs02 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_pairs03 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_pairs04 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_pairs05 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_pairs06 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_pairs07 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_pairs08 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_pairs_all : sliceLedger (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0341_pairs01, w150D6Packet0341_pairs02, w150D6Packet0341_pairs03, w150D6Packet0341_pairs04, w150D6Packet0341_pairs05, w150D6Packet0341_pairs06, w150D6Packet0341_pairs07, w150D6Packet0341_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_volumes01 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_volumes02 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_volumes03 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_volumes04 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_volumes05 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_volumes06 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_volumes07 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_volumes08 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_volumes09 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_volumes10 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_volumes_all : sliceLedger (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0341_volumes01, w150D6Packet0341_volumes02, w150D6Packet0341_volumes03, w150D6Packet0341_volumes04, w150D6Packet0341_volumes05, w150D6Packet0341_volumes06, w150D6Packet0341_volumes07, w150D6Packet0341_volumes08, w150D6Packet0341_volumes09, w150D6Packet0341_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0341 : List (ChamberPacket 5) := [w150D6Packet0341Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_checked : w150D6Packet0341.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0341_misc w150D6Packet0341_vertices_all_standard w150D6Packet0341_planes_all w150D6Packet0341_pairs_all w150D6Packet0341_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0341_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0341) 32651735040000000000000 29901312000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0342Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13282, 14312, 15964, 16994, 18192, 18456], 27⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 8, 9, 4], ![0, 10, 11, 8, 3, 4], ![0, 10, 11, 8, 9, 4], ![0, 10, 11, 12, 3, 4], ![0, 10, 11, 12, 13, 4], ![0, 10, 11, 13, 9, 4], ![0, 10, 11, 13, 9, 14], ![0, 10, 15, 1, 8, 9], ![0, 10, 15, 11, 8, 9], ![0, 10, 15, 11, 9, 14], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 5], ![0, 16, 2, 7, 6, 5], ![0, 16, 17, 3, 4, 5], ![0, 16, 17, 3, 6, 5], ![0, 16, 17, 18, 3, 4], ![0, 16, 17, 18, 4, 19], ![0, 16, 17, 4, 19, 20], ![0, 16, 17, 4, 20, 5], ![0, 16, 21, 7, 6, 5], ![0, 16, 21, 17, 6, 5], ![0, 16, 21, 17, 20, 5], ![0, 10, 1, 2, 3, 6], ![0, 10, 1, 2, 7, 6], ![0, 10, 1, 8, 3, 6], ![0, 10, 11, 8, 3, 6], ![0, 10, 11, 12, 18, 3], ![0, 10, 11, 17, 3, 6], ![0, 10, 11, 17, 18, 3], ![0, 10, 16, 2, 3, 6], ![0, 10, 16, 2, 7, 6], ![0, 10, 16, 17, 3, 6], ![0, 10, 16, 17, 18, 3], ![0, 10, 16, 21, 7, 6], ![0, 10, 16, 21, 17, 6], ![0, 10, 15, 1, 7, 6], ![0, 10, 15, 1, 8, 6], ![0, 10, 15, 21, 7, 6], ![0, 10, 15, 21, 17, 6], ![0, 10, 15, 11, 8, 6], ![0, 10, 15, 11, 17, 6], ![0, 22, 1, 7, 6, 5], ![0, 22, 1, 8, 6, 5], ![0, 22, 1, 8, 9, 5], ![0, 22, 15, 1, 8, 9], ![0, 22, 15, 11, 8, 9], ![0, 22, 15, 11, 9, 14], ![0, 22, 15, 1, 7, 6], ![0, 22, 15, 1, 8, 6], ![0, 22, 15, 21, 7, 6], ![0, 22, 15, 21, 17, 6], ![0, 22, 15, 11, 8, 6], ![0, 22, 15, 11, 17, 6], ![0, 22, 21, 7, 6, 5], ![0, 22, 21, 17, 6, 5], ![0, 22, 21, 17, 20, 5], ![0, 22, 23, 15, 21, 17], ![0, 22, 23, 15, 11, 17], ![0, 22, 23, 24, 11, 17], ![0, 25, 10, 16, 17, 18], ![0, 25, 10, 16, 21, 17], ![0, 25, 10, 11, 12, 18], ![0, 25, 10, 11, 17, 18], ![0, 25, 10, 15, 21, 17], ![0, 25, 10, 15, 11, 17], ![0, 25, 24, 11, 12, 18], ![0, 25, 24, 11, 17, 18], ![0, 25, 24, 26, 12, 18], ![0, 25, 23, 15, 21, 17], ![0, 25, 23, 15, 11, 17], ![0, 25, 23, 24, 11, 17]], [
      ⟨⟨![⟨0, 131⟩, ⟨37, 0⟩, ⟨45, 0⟩, ⟨0, 139⟩, ⟨0, 139⟩], ⟨0, 199684⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 131⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 139⟩, ⟨0, 139⟩], ⟨0, 199684⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨47, 0⟩, ⟨0, 43⟩], ⟨0, 26428⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨676, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨676, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 140196⟩⟩, [0, 1, 2, 3, 4, 5], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩], ⟨0, 5612⟩⟩, [0, 1, 2, 3, 4, 5], [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 55⟩, ⟨0, 47⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 151828⟩⟩, [0, 1, 2, 3, 4, 5], [67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 41⟩, ⟨0, 45⟩, ⟨47, 0⟩, ⟨0, 43⟩], ⟨0, 26428⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨51, 0⟩, ⟨0, 39⟩], ⟨0, 23724⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨34412, 0⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [6, 7, 8], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 52, 53, 54], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 61, 62, 63]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 87336⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 45⟩, ⟨0, 49⟩, ⟨51, 0⟩, ⟨0, 39⟩], ⟨0, 23724⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 94⟩, ⟨51, 0⟩, ⟨0, 1974⟩], ⟨0, 1331784⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨51, 0⟩, ⟨141, 0⟩], ⟨97956, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨2115, 0⟩, ⟨0, 2021⟩, ⟨0, 2209⟩, ⟨2295, 0⟩, ⟨2115, 0⟩], ⟨1548540, 0⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 141⟩], ⟨0, 150408⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 45⟩, ⟨0, 49⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨37116, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 30420⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 90⟩], ⟨0, 111060⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨39348, 0⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨39348, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 139⟩], ⟨0, 146824⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 139⟩], ⟨0, 146824⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 45⟩, ⟨49, 0⟩], ⟨35764, 0⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [18, 19, 20], [27, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 87336⟩⟩, [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 37, 38, 39, 40, 41, 42, 67, 68], [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 71, 72]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]⟩,
      ⟨⟨![⟨2352, 0⟩, ⟨0, 4655⟩, ⟨0, 4459⟩, ⟨1980, 0⟩, ⟨0, 8967⟩], ⟨0, 8767992⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 45⟩, ⟨147, 0⟩], ⟨102012, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 1176⟩, ⟨1225, 0⟩, ⟨1127, 0⟩, ⟨0, 1080⟩, ⟨1176, 0⟩], ⟨858336, 0⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 4⟩, ⟨0, 147⟩], ⟨0, 156696⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 45⟩, ⟨51, 0⟩], ⟨37116, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 48⟩], ⟨0, 32448⟩⟩, [23, 24, 67], [25, 26, 68]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨45, 0⟩, ⟨0, 147⟩], ⟨0, 102012⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 44⟩, ⟨51, 0⟩], ⟨38232, 0⟩⟩, [27], [28, 29]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 44⟩, ⟨51, 0⟩], ⟨38232, 0⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨0, 2068⟩, ⟨51, 0⟩, ⟨125, 0⟩, ⟨0, 2244⟩, ⟨0, 2244⟩], ⟨0, 3842784⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨2021, 0⟩, ⟨0, 2397⟩, ⟨0, 2365⟩, ⟨2193, 0⟩, ⟨0, 2397⟩], ⟨0, 1908612⟩⟩, [30, 31], [32]⟩,
      ⟨⟨![⟨0, 2021⟩, ⟨0, 2397⟩, ⟨0, 2021⟩, ⟨0, 2193⟩, ⟨0, 2397⟩], ⟨0, 6454572⟩⟩, [30, 31, 32], [33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 52860⟩⟩, [30, 31, 32], [37, 38, 39, 40, 41, 42]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 153⟩], ⟨0, 213204⟩⟩, [30, 31, 32, 37, 38], [41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 36504⟩⟩, [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48], [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 144252⟩⟩, [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48], [67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]⟩,
      ⟨⟨![⟨0, 2021⟩, ⟨0, 2397⟩, ⟨0, 2021⟩, ⟨0, 2193⟩, ⟨2397, 0⟩], ⟨0, 3213828⟩⟩, [33, 35], [34, 36]⟩,
      ⟨⟨![⟨0, 6439⟩, ⟨0, 2397⟩, ⟨0, 1645⟩, ⟨0, 6987⟩, ⟨0, 2397⟩], ⟨0, 11423412⟩⟩, [33], [35, 36]⟩,
      ⟨⟨![⟨0, 188⟩, ⟨2397, 0⟩, ⟨2209, 0⟩, ⟨0, 204⟩, ⟨2397, 0⟩], ⟨3970152, 0⟩⟩, [33, 34, 35, 36], [37, 38, 39, 40, 41, 42]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 0⟩, ⟨0, 94⟩, ⟨0, 102⟩, ⟨0, 2397⟩], ⟨0, 1783008⟩⟩, [33, 34, 35, 36], [43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 188⟩, ⟨2397, 0⟩, ⟨2209, 0⟩, ⟨0, 204⟩, ⟨0, 4794⟩], ⟨0, 890964⟩⟩, [34], [35, 36]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 29744⟩⟩, [37], [38]⟩,
      ⟨⟨![⟨0, 705⟩, ⟨0, 799⟩, ⟨0, 671⟩, ⟨0, 765⟩, ⟨0, 799⟩], ⟨0, 2186764⟩⟩, [37, 38], [39, 40]⟩,
      ⟨⟨![⟨0, 705⟩, ⟨0, 799⟩, ⟨0, 671⟩, ⟨0, 765⟩, ⟨867, 0⟩], ⟨0, 1060548⟩⟩, [39], [40]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 51⟩, ⟨0, 145⟩, ⟨0, 102⟩, ⟨0, 2550⟩], ⟨0, 1943352⟩⟩, [39, 40], [41, 42]⟩,
      ⟨⟨![⟨0, 1034⟩, ⟨0, 1173⟩, ⟨0, 983⟩, ⟨0, 1122⟩, ⟨0, 1122⟩], ⟨0, 3173544⟩⟩, [41, 45], [42, 46]⟩,
      ⟨⟨![⟨2068, 0⟩, ⟨0, 51⟩, ⟨0, 125⟩, ⟨2244, 0⟩, ⟨2244, 0⟩], ⟨3842784, 0⟩⟩, [43], [44]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 106308⟩⟩, [43, 44, 47], [45, 46, 48]⟩,
      ⟨⟨![⟨0, 1927⟩, ⟨0, 2295⟩, ⟨0, 1927⟩, ⟨0, 2091⟩, ⟨0, 2091⟩], ⟨0, 6028164⟩⟩, [43, 44], [47, 48]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨0, 765⟩, ⟨0, 671⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨0, 622152⟩⟩, [45, 46], [47, 48]⟩,
      ⟨⟨![⟨129, 0⟩, ⟨0, 86⟩, ⟨0, 86⟩, ⟨139, 0⟩, ⟨0, 0⟩], ⟨54588, 0⟩⟩, [49], [50, 51]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [49, 50, 51], [52, 53, 54]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 51⟩, ⟨0, 41⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 103692⟩⟩, [49, 50, 51], [55, 56, 57, 58, 59, 60]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [49, 50, 51], [61, 62, 63]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 22524⟩⟩, [49, 50, 51], [64, 65, 66]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨27984, 0⟩⟩, [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66], [67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]⟩,
      ⟨⟨![⟨129, 0⟩, ⟨0, 81⟩, ⟨0, 91⟩, ⟨139, 0⟩, ⟨0, 0⟩], ⟨54588, 0⟩⟩, [50], [51]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨0, 14100⟩⟩, [52], [53, 54]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 16944⟩⟩, [52, 53, 54], [55, 56, 57, 58, 59, 60]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [52, 53, 54], [64, 65, 66]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨0, 14100⟩⟩, [53], [54]⟩,
      ⟨⟨![⟨660, 0⟩, ⟨0, 17⟩, ⟨0, 71⟩, ⟨748, 0⟩, ⟨0, 0⟩], ⟨745536, 0⟩⟩, [55], [56]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 17⟩, ⟨0, 11⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 69804⟩⟩, [55, 56, 59], [57, 58, 60]⟩,
      ⟨⟨![⟨0, 615⟩, ⟨0, 765⟩, ⟨0, 615⟩, ⟨0, 697⟩, ⟨0, 0⟩], ⟨0, 1510500⟩⟩, [55, 56], [59, 60]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨16944, 0⟩⟩, [55, 56, 57, 58, 59, 60], [61, 62, 63]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 35916⟩⟩, [55, 56, 57, 58, 59, 60], [64, 65, 66]⟩,
      ⟨⟨![⟨0, 330⟩, ⟨0, 391⟩, ⟨0, 313⟩, ⟨0, 374⟩, ⟨0, 0⟩], ⟨0, 790152⟩⟩, [57], [58]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 255⟩, ⟨0, 225⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨0, 231720⟩⟩, [57, 58], [59, 60]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 3804⟩⟩, [61], [62, 63]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [61, 62, 63], [64, 65, 66]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 22⟩, ⟨0, 0⟩], ⟨0, 7608⟩⟩, [62], [63]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [64, 71, 76], [65, 72, 77]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 34596⟩⟩, [64, 65, 76, 77], [66, 78]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [67, 68], [69, 70]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 51⟩], ⟨0, 141612⟩⟩, [67, 68, 69, 70, 71, 72], [73, 74, 75]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4260⟩⟩, [67, 68, 69, 70, 71, 72], [76, 77, 78]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 90⟩], ⟨0, 6156⟩⟩, [69, 73], [70, 74]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 29304⟩⟩, [69, 70, 73, 74, 75], [71, 72, 76, 77, 78]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨90, 0⟩], ⟨0, 46296⟩⟩, [73, 74], [75]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 10, 10, 10, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [10, 10, 10, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 18, 18, 19, 19, 20, 20, 20, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [18, 18, 19, 19, 20, 20, 20, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [21, 22, 22, 20, 20, 20, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [22, 22, 20, 20, 20, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [23, 20, 20, 20, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [20, 20, 20, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [24, 24, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [25, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [26, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [28, 28, 28, 28, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [33, 34, 34, 35, 35, 36, 36, 36, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [34, 34, 35, 35, 36, 36, 36, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [37, 38, 38, 36, 36, 36, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [38, 38, 36, 36, 36, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [39, 36, 36, 36, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [36, 36, 36, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [40, 40, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [41, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [42, 43, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [43, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [49, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [53, 53, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [49, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [54, 55, 55, 46, 46, 31, 31, 31, 31, 31, 31, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [55, 55, 46, 46, 31, 31, 31, 31, 31, 31, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [56, 57, 57, 31, 31, 31, 31, 31, 31, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [57, 57, 31, 31, 31, 31, 31, 31, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [58, 31, 31, 31, 31, 31, 31, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [31, 31, 31, 31, 31, 31, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [59, 60, 60, 61, 61, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [60, 60, 61, 61, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [58, 62, 62, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [62, 62, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [60, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48], [63, 63, 64, 64, 64, 65, 65, 65, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [69, 64, 64, 64, 65, 65, 65, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [64, 64, 64, 65, 65, 65, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [70, 70, 71, 71, 71, 71, 71, 71, 12, 12, 12, 72, 72, 72, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [73, 71, 71, 71, 71, 71, 71, 12, 12, 12, 72, 72, 72, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [71, 71, 71, 71, 71, 71, 12, 12, 12, 72, 72, 72, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [74, 75, 75, 76, 76, 77, 77, 77, 78, 78, 78, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [75, 75, 76, 76, 77, 77, 77, 78, 78, 78, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [79, 80, 80, 77, 77, 77, 78, 78, 78, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [80, 80, 77, 77, 77, 78, 78, 78, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [75, 77, 77, 77, 78, 78, 78, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [77, 77, 77, 78, 78, 78, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [81, 81, 82, 82, 82, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [83, 82, 82, 82, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [82, 82, 82, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [84, 85, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [85, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68], [38, 86, 86, 31, 31, 87, 87, 87, 88, 88, 88], [86, 86, 31, 31, 87, 87, 87, 88, 88, 88], [89, 90, 90, 87, 87, 87, 88, 88, 88], [90, 90, 87, 87, 87, 88, 88, 88], [84, 87, 87, 87, 88, 88, 88], [87, 87, 87, 88, 88, 88], [89, 91, 90, 90, 90], [91, 90, 90, 90], [90, 90, 90], [84, 85], [85], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0602 w150MassD6Chunk0602_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0602 w150MassD6Chunk0602_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0602 w150MassD6Chunk0602_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0602 w150MassD6Chunk0602_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0602 w150MassD6Chunk0602_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0602 w150MassD6Chunk0602_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0602 w150MassD6Chunk0602_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0602 w150MassD6Chunk0602_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0602 w150MassD6Chunk0602_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0602 w150MassD6Chunk0602_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0602 w150MassD6Chunk0602_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0603 w150MassD6Chunk0603_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0603 w150MassD6Chunk0603_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0603 w150MassD6Chunk0603_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0603 w150MassD6Chunk0603_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0603 w150MassD6Chunk0603_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0603 w150MassD6Chunk0603_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0603 w150MassD6Chunk0603_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0603 w150MassD6Chunk0603_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0603 w150MassD6Chunk0603_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0603 w150MassD6Chunk0603_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0603 w150MassD6Chunk0603_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0604 w150MassD6Chunk0604_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0604 w150MassD6Chunk0604_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0604 w150MassD6Chunk0604_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0604 w150MassD6Chunk0604_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0604 w150MassD6Chunk0604_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0604 w150MassD6Chunk0604_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0604 w150MassD6Chunk0604_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0604 w150MassD6Chunk0604_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0604 w150MassD6Chunk0604_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0604 w150MassD6Chunk0604_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0604 w150MassD6Chunk0604_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0605 w150MassD6Chunk0605_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0605 w150MassD6Chunk0605_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0605 w150MassD6Chunk0605_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0605 w150MassD6Chunk0605_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0605 w150MassD6Chunk0605_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0605 w150MassD6Chunk0605_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0605 w150MassD6Chunk0605_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0605 w150MassD6Chunk0605_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0605 w150MassD6Chunk0605_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0605 w150MassD6Chunk0605_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0605 w150MassD6Chunk0605_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0606 w150MassD6Chunk0606_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0606 w150MassD6Chunk0606_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0606 w150MassD6Chunk0606_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0606 w150MassD6Chunk0606_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0606 w150MassD6Chunk0606_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0606 w150MassD6Chunk0606_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0606 w150MassD6Chunk0606_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0606 w150MassD6Chunk0606_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0606 w150MassD6Chunk0606_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0606 w150MassD6Chunk0606_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0606 w150MassD6Chunk0606_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0607 w150MassD6Chunk0607_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0607 w150MassD6Chunk0607_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0607 w150MassD6Chunk0607_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0607 w150MassD6Chunk0607_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0607 w150MassD6Chunk0607_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0607 w150MassD6Chunk0607_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0607 w150MassD6Chunk0607_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0607 w150MassD6Chunk0607_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0607 w150MassD6Chunk0607_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0607 w150MassD6Chunk0607_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0607 w150MassD6Chunk0607_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0608 w150MassD6Chunk0608_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0608 w150MassD6Chunk0608_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0608 w150MassD6Chunk0608_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0608 w150MassD6Chunk0608_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0608 w150MassD6Chunk0608_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0608 w150MassD6Chunk0608_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0608 w150MassD6Chunk0608_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0608 w150MassD6Chunk0608_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0608 w150MassD6Chunk0608_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0608 w150MassD6Chunk0608_checked ⟨9, by decide⟩],
    161390602950985728260060282036118072660851465084627608246448374926881069694671307719365695210471858403246068726935584768⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0343Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8964, 9540, 10596, 11352, 12132, 12216], 18⟩, [⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 6, 4], ![0, 1, 3, 8, 4, 5], ![0, 1, 3, 8, 9, 5], ![0, 1, 3, 10, 8, 9], ![0, 1, 3, 10, 11, 8], ![0, 1, 3, 11, 6, 4], ![0, 1, 3, 11, 8, 4], ![0, 1, 12, 7, 6, 4], ![0, 1, 12, 11, 6, 4], ![0, 1, 12, 11, 8, 4], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 4], ![0, 13, 2, 7, 6, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 4], ![0, 13, 14, 15, 4, 5], ![0, 16, 3, 8, 4, 5], ![0, 16, 3, 8, 9, 5], ![0, 16, 3, 10, 8, 9], ![0, 16, 3, 10, 11, 8], ![0, 16, 3, 11, 6, 4], ![0, 16, 3, 11, 8, 4], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 4], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 8, 4, 5], ![0, 16, 17, 8, 9, 5], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [0, 12, 15, 24], [1, 13, 16, 25]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [0, 1, 12, 13], [2, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨29304, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2468, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 27, 28], [12, 13, 14, 15, 16, 17, 24, 25, 26, 29]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨80040, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨90, 0⟩], ⟨6156, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨30420, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨180, 0⟩, ⟨2021, 0⟩, ⟨2209, 0⟩, ⟨0, 0⟩, ⟨180, 0⟩], ⟨2582460, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨57388, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨54684, 0⟩⟩, [5, 20], [6, 21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 90⟩], ⟨0, 6156⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 360⟩, ⟨0, 2021⟩, ⟨0, 2209⟩, ⟨0, 0⟩, ⟨3870, 0⟩], ⟨54900, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨43, 0⟩], ⟨26836, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨43, 0⟩], ⟨26836, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨79128, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩], ⟨30216, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨79128, 0⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [18, 27], [19, 28]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨0, 19200⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨51540, 0⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨80040, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨43, 0⟩], ⟨0, 72060⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨43, 0⟩], ⟨30216, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 13, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 1, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [1, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [0, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [18, 19, 19, 20, 20, 4, 4, 4, 21, 21, 21], [19, 19, 20, 20, 4, 4, 4, 21, 21, 21], [10, 22, 22, 4, 4, 4, 21, 21, 21], [22, 22, 4, 4, 4, 21, 21, 21], [23, 4, 4, 4, 21, 21, 21], [4, 4, 4, 21, 21, 21], [0, 17, 24, 24, 24], [17, 24, 24, 24], [24, 24, 24], [18, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0608 w150MassD6Chunk0608_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨6, by decide⟩],
    161390602950985728260060282036118072660851465084627608246448374926881069693957683873012715428399040447049996345832112128⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_misc : w150D6Packet0343Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_vertices01 : sliceAll w150D6Packet0343Packet.geometry.vertices (fastVertexTest w150D6Packet0343Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_vertices02 : sliceAll w150D6Packet0343Packet.geometry.vertices (fastVertexTest w150D6Packet0343Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_vertices03 : sliceAll w150D6Packet0343Packet.geometry.vertices (fastVertexTest w150D6Packet0343Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_vertices04 : sliceAll w150D6Packet0343Packet.geometry.vertices (fastVertexTest w150D6Packet0343Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_vertices05 : sliceAll w150D6Packet0343Packet.geometry.vertices (fastVertexTest w150D6Packet0343Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_vertices_all : sliceLedger w150D6Packet0343Packet.geometry.vertices (fastVertexTest w150D6Packet0343Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0343_vertices01, w150D6Packet0343_vertices02, w150D6Packet0343_vertices03, w150D6Packet0343_vertices04, w150D6Packet0343_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_vertices_all_standard : sliceLedger w150D6Packet0343Packet.geometry.vertices (w150D6Packet0343Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0343_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_planes01 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_planes02 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_planes03 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_planes04 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_planes05 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_planes06 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_planes07 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_planes08 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_planes09 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_planes_all : sliceLedger w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0343_planes01, w150D6Packet0343_planes02, w150D6Packet0343_planes03, w150D6Packet0343_planes04, w150D6Packet0343_planes05, w150D6Packet0343_planes06, w150D6Packet0343_planes07, w150D6Packet0343_planes08, w150D6Packet0343_planes09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_pairs01 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_pairs02 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_pairs03 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_pairs04 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_pairs05 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_pairs06 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_pairs07 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_pairs08 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_pairs_all : sliceLedger (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0343_pairs01, w150D6Packet0343_pairs02, w150D6Packet0343_pairs03, w150D6Packet0343_pairs04, w150D6Packet0343_pairs05, w150D6Packet0343_pairs06, w150D6Packet0343_pairs07, w150D6Packet0343_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_volumes01 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_volumes02 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_volumes03 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_volumes04 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_volumes05 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_volumes06 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_volumes07 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_volumes08 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_volumes09 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_volumes10 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_volumes_all : sliceLedger (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0343_volumes01, w150D6Packet0343_volumes02, w150D6Packet0343_volumes03, w150D6Packet0343_volumes04, w150D6Packet0343_volumes05, w150D6Packet0343_volumes06, w150D6Packet0343_volumes07, w150D6Packet0343_volumes08, w150D6Packet0343_volumes09, w150D6Packet0343_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0343 : List (ChamberPacket 5) := [w150D6Packet0343Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_checked : w150D6Packet0343.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0343_misc w150D6Packet0343_vertices_all_standard w150D6Packet0343_planes_all w150D6Packet0343_pairs_all w150D6Packet0343_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0343_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0343) 32651735040000000000000 26777088000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0344Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8092, 8172, 9724, 9804, 10784, 11024], 16⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 3, 4], ![0, 1, 8, 9, 10, 4], ![0, 1, 8, 11, 4, 5], ![0, 1, 8, 11, 10, 4], ![0, 1, 12, 2, 3, 4], ![0, 1, 12, 9, 3, 4], ![0, 1, 12, 9, 10, 4], ![0, 13, 14, 12, 9, 10], ![0, 13, 1, 12, 9, 10], ![0, 13, 1, 8, 9, 10], ![0, 13, 1, 8, 11, 10], ![0, 15, 1, 7, 6, 5], ![0, 15, 1, 8, 6, 5], ![0, 15, 1, 8, 11, 5], ![0, 15, 13, 1, 8, 11]], [
      ⟨⟨![⟨49, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨4, 0⟩, ⟨98, 0⟩], ⟨123180, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 45⟩, ⟨98, 0⟩], ⟨68496, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [0, 1, 2, 16], [3, 4, 5, 6, 7, 8, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩], ⟨0, 34248⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩, ⟨4, 0⟩, ⟨94, 0⟩], ⟨120492, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 34020⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 109776⟩⟩, [3, 4, 17], [7, 8, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47340⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 888⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩, ⟨49, 0⟩], ⟨52104, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨16392, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [10, 11, 11, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [11, 11, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [7, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [12, 12, 4, 4, 4, 4, 5, 5, 5, 5], [10, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 5, 5, 5, 5], [13, 13, 13, 14, 14, 14, 14], [15, 15, 14, 14, 14, 14], [16, 14, 14, 14, 14], [14, 14, 14, 14], [2, 2, 17], [8, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨7, by decide⟩],
    161390602950985728260060282036118072660851465084627608246448374926881069694715909209762753921453729383332562456541134848⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_misc : w150D6Packet0344Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_vertices01 : sliceAll w150D6Packet0344Packet.geometry.vertices (fastVertexTest w150D6Packet0344Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_vertices02 : sliceAll w150D6Packet0344Packet.geometry.vertices (fastVertexTest w150D6Packet0344Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_vertices03 : sliceAll w150D6Packet0344Packet.geometry.vertices (fastVertexTest w150D6Packet0344Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_vertices04 : sliceAll w150D6Packet0344Packet.geometry.vertices (fastVertexTest w150D6Packet0344Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_vertices_all : sliceLedger w150D6Packet0344Packet.geometry.vertices (fastVertexTest w150D6Packet0344Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0344_vertices01, w150D6Packet0344_vertices02, w150D6Packet0344_vertices03, w150D6Packet0344_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_vertices_all_standard : sliceLedger w150D6Packet0344Packet.geometry.vertices (w150D6Packet0344Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0344_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_planes01 : sliceAll w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_planes02 : sliceAll w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_planes03 : sliceAll w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_planes04 : sliceAll w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_planes05 : sliceAll w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_planes06 : sliceAll w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_planes_all : sliceLedger w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0344_planes01, w150D6Packet0344_planes02, w150D6Packet0344_planes03, w150D6Packet0344_planes04, w150D6Packet0344_planes05, w150D6Packet0344_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_pairs01 : sliceAll (List.range w150D6Packet0344Packet.geometry.faces.length) w150D6Packet0344Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_pairs02 : sliceAll (List.range w150D6Packet0344Packet.geometry.faces.length) w150D6Packet0344Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_pairs03 : sliceAll (List.range w150D6Packet0344Packet.geometry.faces.length) w150D6Packet0344Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_pairs04 : sliceAll (List.range w150D6Packet0344Packet.geometry.faces.length) w150D6Packet0344Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_pairs05 : sliceAll (List.range w150D6Packet0344Packet.geometry.faces.length) w150D6Packet0344Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_pairs_all : sliceLedger (List.range w150D6Packet0344Packet.geometry.faces.length) w150D6Packet0344Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0344_pairs01, w150D6Packet0344_pairs02, w150D6Packet0344_pairs03, w150D6Packet0344_pairs04, w150D6Packet0344_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_volumes01 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_volumes02 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_volumes03 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_volumes04 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_volumes05 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_volumes06 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_volumes07 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_volumes_all : sliceLedger (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0344_volumes01, w150D6Packet0344_volumes02, w150D6Packet0344_volumes03, w150D6Packet0344_volumes04, w150D6Packet0344_volumes05, w150D6Packet0344_volumes06, w150D6Packet0344_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0344 : List (ChamberPacket 5) := [w150D6Packet0344Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_checked : w150D6Packet0344.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0344_misc w150D6Packet0344_vertices_all_standard w150D6Packet0344_planes_all w150D6Packet0344_pairs_all w150D6Packet0344_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0344_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0344) 32651735040000000000000 3527193600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0345 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5540, 5580, 5600, 5640, 6740, 6900], 10⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨912, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨912, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨12, by decide⟩],
    161390602950985728260060282036118072660851465084627608246448374926881069694716083434333968404839705777678001209824247808⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0345_fast : w150D6Packet0345.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0345_checked : w150D6Packet0345.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0345_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0345_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0345) 32651735040000000000000 48614400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0346Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8104, 8264, 9784, 9816, 10784, 10848], 16⟩, [⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 3, 10, 11, 12], ![0, 9, 3, 4, 12, 5], ![0, 9, 3, 4, 10, 12], ![0, 9, 3, 11, 13, 14], ![0, 9, 3, 11, 14, 12], ![0, 9, 3, 14, 12, 5], ![0, 9, 3, 14, 7, 5], ![0, 9, 3, 6, 13, 14], ![0, 9, 3, 6, 14, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 7], ![0, 9, 2, 3, 7, 5], ![0, 15, 8, 2, 6, 7], ![0, 15, 9, 2, 6, 7], ![0, 15, 9, 6, 13, 14], ![0, 15, 9, 6, 14, 7]], [
      ⟨⟨![⟨12, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩], ⟨34428, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨24, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨24, 0⟩], ⟨43188, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 16], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨32700, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 34428⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [4, 7, 8, 11, 18], [5, 6, 9, 10, 12, 19]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩], ⟨140636, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨19704, 0⟩⟩, [4, 5, 6], [13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨86832, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 45⟩, ⟨49, 0⟩], ⟨0, 19704⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 94⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 140636⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨24640, 0⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩], ⟨29576, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨49, 0⟩, ⟨93, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨138168, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨44, 0⟩, ⟨47, 0⟩], ⟨138168, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 49⟩, ⟨0, 93⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 138168⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2468, 0⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8], [9, 6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8], [6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8], [10, 5, 5, 11, 11, 12, 12, 12, 8, 8, 8, 8], [5, 5, 11, 11, 12, 12, 12, 8, 8, 8, 8], [13, 14, 14, 12, 12, 12, 8, 8, 8, 8], [14, 14, 12, 12, 12, 8, 8, 8, 8], [5, 12, 12, 12, 8, 8, 8, 8], [12, 12, 12, 8, 8, 8, 8], [15, 15, 8, 8, 8, 8], [16, 8, 8, 8, 8], [8, 8, 8, 8], [2, 2, 2], [17, 17], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨8, by decide⟩],
    161390602950985728260060282036118072660851465084624157373274979644987349393736894544833633248654793403630116286549196800⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_misc : w150D6Packet0346Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_vertices01 : sliceAll w150D6Packet0346Packet.geometry.vertices (fastVertexTest w150D6Packet0346Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_vertices02 : sliceAll w150D6Packet0346Packet.geometry.vertices (fastVertexTest w150D6Packet0346Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_vertices03 : sliceAll w150D6Packet0346Packet.geometry.vertices (fastVertexTest w150D6Packet0346Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_vertices04 : sliceAll w150D6Packet0346Packet.geometry.vertices (fastVertexTest w150D6Packet0346Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_vertices_all : sliceLedger w150D6Packet0346Packet.geometry.vertices (fastVertexTest w150D6Packet0346Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0346_vertices01, w150D6Packet0346_vertices02, w150D6Packet0346_vertices03, w150D6Packet0346_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_vertices_all_standard : sliceLedger w150D6Packet0346Packet.geometry.vertices (w150D6Packet0346Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0346_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_planes01 : sliceAll w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_planes02 : sliceAll w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_planes03 : sliceAll w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_planes04 : sliceAll w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_planes05 : sliceAll w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_planes06 : sliceAll w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_planes_all : sliceLedger w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0346_planes01, w150D6Packet0346_planes02, w150D6Packet0346_planes03, w150D6Packet0346_planes04, w150D6Packet0346_planes05, w150D6Packet0346_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_pairs01 : sliceAll (List.range w150D6Packet0346Packet.geometry.faces.length) w150D6Packet0346Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_pairs02 : sliceAll (List.range w150D6Packet0346Packet.geometry.faces.length) w150D6Packet0346Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_pairs03 : sliceAll (List.range w150D6Packet0346Packet.geometry.faces.length) w150D6Packet0346Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_pairs04 : sliceAll (List.range w150D6Packet0346Packet.geometry.faces.length) w150D6Packet0346Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_pairs05 : sliceAll (List.range w150D6Packet0346Packet.geometry.faces.length) w150D6Packet0346Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_pairs_all : sliceLedger (List.range w150D6Packet0346Packet.geometry.faces.length) w150D6Packet0346Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0346_pairs01, w150D6Packet0346_pairs02, w150D6Packet0346_pairs03, w150D6Packet0346_pairs04, w150D6Packet0346_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_volumes01 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_volumes02 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_volumes03 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_volumes04 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_volumes05 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_volumes06 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_volumes07 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_volumes_all : sliceLedger (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0346_volumes01, w150D6Packet0346_volumes02, w150D6Packet0346_volumes03, w150D6Packet0346_volumes04, w150D6Packet0346_volumes05, w150D6Packet0346_volumes06, w150D6Packet0346_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0346 : List (ChamberPacket 5) := [w150D6Packet0346Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_checked : w150D6Packet0346.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0346_misc w150D6Packet0346_vertices_all_standard w150D6Packet0346_planes_all w150D6Packet0346_pairs_all w150D6Packet0346_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0346_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0346) 32651735040000000000000 1714176000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0347Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10190, 10294, 12178, 12282, 13472, 13584], 20⟩, [⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 3, 7, 6], ![0, 1, 3, 8, 9, 10], ![0, 1, 3, 7, 8, 10], ![0, 1, 3, 7, 10, 6], ![0, 1, 3, 9, 11, 12], ![0, 1, 3, 9, 12, 10], ![0, 1, 3, 4, 11, 12], ![0, 1, 3, 4, 12, 5], ![0, 1, 3, 12, 10, 6], ![0, 1, 3, 12, 5, 6], ![0, 13, 3, 9, 11, 12], ![0, 13, 3, 9, 12, 10], ![0, 13, 3, 4, 11, 12], ![0, 13, 3, 4, 12, 5], ![0, 13, 3, 12, 10, 6], ![0, 13, 3, 12, 5, 6], ![0, 13, 14, 12, 10, 6], ![0, 13, 14, 12, 5, 6], ![0, 13, 14, 15, 10, 6], ![0, 13, 16, 4, 11, 12], ![0, 13, 16, 4, 12, 5], ![0, 13, 16, 14, 12, 5], ![0, 13, 3, 8, 9, 10], ![0, 13, 3, 7, 8, 10], ![0, 13, 3, 7, 10, 6], ![0, 13, 17, 8, 9, 10], ![0, 13, 18, 17, 8, 10], ![0, 13, 18, 7, 8, 10], ![0, 13, 18, 7, 10, 6], ![0, 13, 18, 15, 10, 6], ![0, 19, 2, 3, 4, 5], ![0, 19, 2, 3, 5, 6], ![0, 19, 2, 3, 7, 6], ![0, 19, 13, 3, 7, 6], ![0, 19, 13, 18, 7, 6], ![0, 19, 13, 18, 15, 6], ![0, 19, 13, 3, 4, 5], ![0, 19, 13, 3, 5, 6], ![0, 19, 13, 16, 4, 5], ![0, 19, 13, 16, 14, 5], ![0, 19, 13, 14, 5, 6], ![0, 19, 13, 14, 15, 6]], [
      ⟨⟨![⟨0, 24⟩, ⟨0, 1⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 26784⟩⟩, [0, 8, 9, 32], [1, 10, 11, 33]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 66384⟩⟩, [0, 1, 32, 33], [2, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨50, 0⟩], ⟨36048, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4268, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1124, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 81960⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [3, 6, 7, 8, 12, 13, 14, 21, 24, 27], [4, 5, 9, 10, 11, 15, 16, 17, 22, 25, 26, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩], ⟨137036, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩, ⟨0, 51⟩], ⟨16104, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 56036⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 46⟩], ⟨0, 29980⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 27512⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 53788⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 46⟩], ⟨0, 31104⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨1132, 0⟩⟩, [12, 13, 14, 15, 16, 17, 21, 22], [18, 19, 20, 23]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨51696, 0⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 47⟩], ⟨0, 134788⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4268⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 1⟩, ⟨0, 23⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 25660⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 44⟩], ⟨0, 28636⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 105948⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 90⟩, ⟨43, 0⟩, ⟨0, 47⟩], ⟨0, 86112⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 50188⟩⟩, [24, 25, 26], [27]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 94⟩, ⟨0, 141⟩, ⟨8, 0⟩, ⟨0, 94⟩], ⟨0, 216372⟩⟩, [24, 25, 26], [28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 47⟩], ⟨18792, 0⟩⟩, [25, 28, 29], [26, 30, 31]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 94⟩], ⟨0, 65808⟩⟩, [28], [29, 30]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨137, 0⟩, ⟨47, 0⟩], ⟨187992, 0⟩⟩, [29, 30], [31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 14256⟩⟩, [32, 33, 34], [35, 36, 37]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6516, 0⟩⟩, [32, 33, 34], [38, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 45⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 45252⟩⟩, [35], [36, 37]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨126252, 0⟩⟩, [35, 36, 37], [38, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [36, 38, 39, 40], [37, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 1⟩, ⟨0, 45⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨0, 47052⟩⟩, [38], [39]⟩,
      ⟨⟨![⟨137, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨135, 0⟩, ⟨135, 0⟩], ⟨295452, 0⟩⟩, [38, 39], [40, 41]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [40, 41], [42, 43]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨105948, 0⟩⟩, [42], [43]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 14, 14, 7, 7, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [14, 14, 7, 7, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [7, 19, 19, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 19, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [21, 22, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [22, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [7, 15, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [15, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [7, 7, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [27, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [7, 7, 7, 7, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [28, 28, 27, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [27, 29, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [29, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [0, 1, 30, 30, 30, 31, 31, 31, 31, 31, 31], [1, 30, 30, 30, 31, 31, 31, 31, 31, 31], [30, 30, 30, 31, 31, 31, 31, 31, 31], [32, 32, 33, 33, 33, 33, 33, 33], [34, 33, 33, 33, 33, 33, 33], [33, 33, 33, 33, 33, 33], [35, 36, 36, 34, 34], [36, 36, 34, 34], [34, 37, 37], [37, 37], [38], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨8, by decide⟩],
    161390602950985728260060282036118072660851465084624157373274979644987352316740169206639469655985773209968487464823685120⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_misc : w150D6Packet0347Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_vertices01 : sliceAll w150D6Packet0347Packet.geometry.vertices (fastVertexTest w150D6Packet0347Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_vertices02 : sliceAll w150D6Packet0347Packet.geometry.vertices (fastVertexTest w150D6Packet0347Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_vertices03 : sliceAll w150D6Packet0347Packet.geometry.vertices (fastVertexTest w150D6Packet0347Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_vertices04 : sliceAll w150D6Packet0347Packet.geometry.vertices (fastVertexTest w150D6Packet0347Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_vertices05 : sliceAll w150D6Packet0347Packet.geometry.vertices (fastVertexTest w150D6Packet0347Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_vertices_all : sliceLedger w150D6Packet0347Packet.geometry.vertices (fastVertexTest w150D6Packet0347Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0347_vertices01, w150D6Packet0347_vertices02, w150D6Packet0347_vertices03, w150D6Packet0347_vertices04, w150D6Packet0347_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_vertices_all_standard : sliceLedger w150D6Packet0347Packet.geometry.vertices (w150D6Packet0347Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0347_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes01 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes02 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes03 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes04 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes05 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes06 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes07 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes08 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes09 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes10 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes11 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes12 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes13 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_planes_all : sliceLedger w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0347_planes01, w150D6Packet0347_planes02, w150D6Packet0347_planes03, w150D6Packet0347_planes04, w150D6Packet0347_planes05, w150D6Packet0347_planes06, w150D6Packet0347_planes07, w150D6Packet0347_planes08, w150D6Packet0347_planes09, w150D6Packet0347_planes10, w150D6Packet0347_planes11, w150D6Packet0347_planes12, w150D6Packet0347_planes13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_pairs01 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_pairs02 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_pairs03 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_pairs04 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_pairs05 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_pairs06 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_pairs07 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_pairs08 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_pairs09 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_pairs10 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_pairs11 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_pairs_all : sliceLedger (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0347_pairs01, w150D6Packet0347_pairs02, w150D6Packet0347_pairs03, w150D6Packet0347_pairs04, w150D6Packet0347_pairs05, w150D6Packet0347_pairs06, w150D6Packet0347_pairs07, w150D6Packet0347_pairs08, w150D6Packet0347_pairs09, w150D6Packet0347_pairs10, w150D6Packet0347_pairs11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes01 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes02 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes03 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes04 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes05 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes06 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes07 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes08 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes09 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes10 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes11 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes12 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes13 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes14 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes15 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volumes_all : sliceLedger (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0347_volumes01, w150D6Packet0347_volumes02, w150D6Packet0347_volumes03, w150D6Packet0347_volumes04, w150D6Packet0347_volumes05, w150D6Packet0347_volumes06, w150D6Packet0347_volumes07, w150D6Packet0347_volumes08, w150D6Packet0347_volumes09, w150D6Packet0347_volumes10, w150D6Packet0347_volumes11, w150D6Packet0347_volumes12, w150D6Packet0347_volumes13, w150D6Packet0347_volumes14, w150D6Packet0347_volumes15] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0347 : List (ChamberPacket 5) := [w150D6Packet0347Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_checked : w150D6Packet0347.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0347_misc w150D6Packet0347_vertices_all_standard w150D6Packet0347_planes_all w150D6Packet0347_pairs_all w150D6Packet0347_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0347_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0347) 32651735040000000000000 2967552000 = true := by decide +kernel

end Goldbach.DS7.Finite

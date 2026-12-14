import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data043
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data044

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data089 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0517Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8268, 8604, 9156, 11940, 12132, 14700], 18⟩, [⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 456, 668, 676, 888], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 507, 507, 668, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 7, 8, 6], ![0, 1, 2, 8, 6, 4], ![0, 1, 2, 8, 9, 4], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 4, 11, 10], ![0, 1, 3, 6, 4, 11], ![0, 1, 8, 6, 4, 11], ![0, 1, 8, 9, 4, 11], ![0, 1, 8, 9, 12, 11], ![0, 13, 3, 4, 5, 10], ![0, 13, 3, 4, 11, 10], ![0, 13, 3, 6, 4, 11], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 4], ![0, 13, 14, 15, 4, 5], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 4], ![0, 16, 2, 7, 3, 6], ![0, 16, 2, 7, 8, 6], ![0, 16, 2, 8, 6, 4], ![0, 16, 2, 8, 9, 4], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 4], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 2, 4, 5], ![0, 16, 17, 2, 9, 4], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 106⟩], ⟨0, 56544⟩⟩, [0, 6, 7], [1, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩], ⟨0, 38076⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [0, 1, 2, 6, 7, 8, 18, 19, 20, 27], [3, 4, 5, 9, 10, 11, 21, 22, 23, 28]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨22980, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 27, 28], [12, 13, 14, 15, 16, 17, 24, 25, 26, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨22980, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 24⟩], ⟨0, 5916⟩⟩, [4, 9], [5, 10, 11]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨19608, 0⟩⟩, [6, 12, 15, 24], [7, 13, 16, 25]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 24⟩], ⟨0, 5916⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 44916⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 64524⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨0, 37620⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 53268⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨77, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨34, 0⟩, ⟨0, 68⟩], ⟨11856, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 34⟩], ⟨0, 3876⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28572⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 43⟩], ⟨0, 40116⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 31992⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 0, 2, 2, 2, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 2, 2, 2, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [9, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [15, 16, 16, 2, 2, 5, 5, 5, 17, 17, 17], [16, 16, 2, 2, 5, 5, 5, 17, 17, 17], [2, 18, 18, 5, 5, 5, 17, 17, 17], [18, 18, 5, 5, 5, 17, 17, 17], [19, 5, 5, 5, 17, 17, 17], [5, 5, 5, 17, 17, 17], [9, 14, 20, 20, 20], [14, 20, 20, 20], [20, 20, 20], [2, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨13, by decide⟩],
    161390602950985728260058146049082151750531927864163637545666302837839226209492331661115698622034754590370808780113838080⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_misc : w150D6Packet0517Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_vertices01 : sliceAll w150D6Packet0517Packet.geometry.vertices (fastVertexTest w150D6Packet0517Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_vertices02 : sliceAll w150D6Packet0517Packet.geometry.vertices (fastVertexTest w150D6Packet0517Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_vertices03 : sliceAll w150D6Packet0517Packet.geometry.vertices (fastVertexTest w150D6Packet0517Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_vertices04 : sliceAll w150D6Packet0517Packet.geometry.vertices (fastVertexTest w150D6Packet0517Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_vertices05 : sliceAll w150D6Packet0517Packet.geometry.vertices (fastVertexTest w150D6Packet0517Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_vertices_all : sliceLedger w150D6Packet0517Packet.geometry.vertices (fastVertexTest w150D6Packet0517Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0517_vertices01, w150D6Packet0517_vertices02, w150D6Packet0517_vertices03, w150D6Packet0517_vertices04, w150D6Packet0517_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_vertices_all_standard : sliceLedger w150D6Packet0517Packet.geometry.vertices (w150D6Packet0517Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0517_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_planes01 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_planes02 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_planes03 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_planes04 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_planes05 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_planes06 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_planes07 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_planes_all : sliceLedger w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0517_planes01, w150D6Packet0517_planes02, w150D6Packet0517_planes03, w150D6Packet0517_planes04, w150D6Packet0517_planes05, w150D6Packet0517_planes06, w150D6Packet0517_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_pairs01 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_pairs02 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_pairs03 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_pairs04 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_pairs05 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_pairs06 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_pairs07 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_pairs08 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_pairs_all : sliceLedger (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0517_pairs01, w150D6Packet0517_pairs02, w150D6Packet0517_pairs03, w150D6Packet0517_pairs04, w150D6Packet0517_pairs05, w150D6Packet0517_pairs06, w150D6Packet0517_pairs07, w150D6Packet0517_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_volumes01 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_volumes02 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_volumes03 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_volumes04 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_volumes05 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_volumes06 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_volumes07 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_volumes08 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_volumes09 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_volumes10 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_volumes_all : sliceLedger (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0517_volumes01, w150D6Packet0517_volumes02, w150D6Packet0517_volumes03, w150D6Packet0517_volumes04, w150D6Packet0517_volumes05, w150D6Packet0517_volumes06, w150D6Packet0517_volumes07, w150D6Packet0517_volumes08, w150D6Packet0517_volumes09, w150D6Packet0517_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0517 : List (ChamberPacket 5) := [w150D6Packet0517Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_checked : w150D6Packet0517.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0517_misc w150D6Packet0517_vertices_all_standard w150D6Packet0517_planes_all w150D6Packet0517_pairs_all w150D6Packet0517_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0517_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0517) 32651735040000000000000 23077324800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0518Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10828, 11061, 11527, 15324, 15516, 18544], 23⟩, [⟨![456, 456, 456, 672, 676, 884], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 456, 456, 668, 676, 888], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![456, 507, 507, 668, 676, 786], 1⟩, ⟨![490, 490, 490, 672, 672, 786], 1⟩, ⟨![494, 494, 494, 660, 672, 786], 1⟩, ⟨![1478, 1478, 1478, 1980, 2028, 2358], 3⟩, ⟨![456, 456, 554, 672, 676, 786], 1⟩, ⟨![456, 505, 505, 672, 676, 786], 1⟩, ⟨![1466, 1466, 1466, 2016, 2028, 2358], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 4, 8, 7], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 6, 7, 9], ![0, 1, 4, 5, 7, 10], ![0, 1, 4, 8, 11, 10], ![0, 1, 4, 8, 7, 10], ![0, 1, 6, 5, 7, 10], ![0, 1, 6, 7, 10, 12], ![0, 1, 6, 7, 9, 12], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 2, 4, 8], ![0, 13, 1, 4, 8, 11], ![0, 13, 14, 4, 8, 11], ![0, 14, 4, 5, 7, 10], ![0, 14, 4, 8, 11, 10], ![0, 14, 4, 8, 7, 10], ![0, 14, 15, 5, 7, 10], ![0, 13, 1, 2, 8, 7], ![0, 13, 1, 2, 7, 9], ![0, 13, 1, 8, 11, 10], ![0, 13, 1, 8, 7, 10], ![0, 13, 1, 7, 10, 12], ![0, 13, 1, 7, 9, 12], ![0, 13, 14, 8, 11, 10], ![0, 13, 14, 8, 7, 10], ![0, 13, 14, 15, 7, 10], ![0, 13, 16, 1, 2, 9], ![0, 13, 16, 1, 9, 12], ![0, 13, 16, 17, 1, 12], ![0, 13, 15, 7, 10, 12], ![0, 13, 15, 7, 9, 12], ![0, 13, 15, 16, 9, 12], ![0, 13, 15, 16, 17, 12], ![0, 13, 15, 16, 18, 17]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 2, 3, 6, 7, 8], [1, 4, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨34, 0⟩, ⟨51, 0⟩], ⟨80580, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩, ⟨51, 0⟩], ⟨80580, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨93828, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨77, 0⟩, ⟨51, 0⟩], ⟨129084, 0⟩⟩, [2, 6], [3, 7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨49344, 0⟩⟩, [4, 9], [5, 10, 11]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 77⟩, ⟨0, 51⟩], ⟨0, 129084⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 19608⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨51, 0⟩], ⟨29820, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨51, 0⟩], ⟨29820, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨51, 0⟩], ⟨29820, 0⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1356, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩], ⟨38556, 0⟩⟩, [12, 13, 14, 15], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨43, 0⟩, ⟨0, 129⟩], ⟨0, 58308⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨45, 0⟩], ⟨35844, 0⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩], ⟨49224, 0⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 12⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨129, 0⟩], ⟨58308, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩], ⟨148596, 0⟩⟩, [20, 22, 23, 26, 27, 28], [21, 24, 25, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨106, 0⟩, ⟨0, 90⟩, ⟨0, 629⟩, ⟨204, 0⟩], ⟨0, 273840⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨208, 0⟩, ⟨12, 0⟩, ⟨306, 0⟩, ⟨2805, 0⟩], ⟨2252292, 0⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨204, 0⟩, ⟨0, 90⟩, ⟨0, 90⟩, ⟨0, 629⟩, ⟨204, 0⟩], ⟨0, 273840⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨71484, 0⟩⟩, [20, 21, 22, 23, 24, 25], [29, 30, 31]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨102, 0⟩, ⟨935, 0⟩], ⟨750764, 0⟩⟩, [20, 21, 22, 23, 24, 25], [32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨78, 0⟩, ⟨0, 20⟩, ⟨176, 0⟩, ⟨715, 0⟩, ⟨1989, 0⟩], ⟨1931748, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨86, 0⟩, ⟨0, 110⟩, ⟨282, 0⟩, ⟨2193, 0⟩, ⟨2193, 0⟩], ⟨3073812, 0⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨282, 0⟩, ⟨0, 110⟩, ⟨86, 0⟩, ⟨86, 0⟩, ⟨2193, 0⟩], ⟨1657908, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨282, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨86, 0⟩, ⟨2193, 0⟩], ⟨1657908, 0⟩⟩, [26, 27], [28]⟩,
      ⟨⟨![⟨0, 192⟩, ⟨102, 0⟩, ⟨102, 0⟩, ⟨935, 0⟩, ⟨102, 0⟩], ⟨702744, 0⟩⟩, [26, 27, 28], [29, 30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨37212, 0⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨71484, 0⟩⟩, [29, 30], [31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨12404, 0⟩⟩, [29, 30, 31], [32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨698, 0⟩, ⟨0, 86⟩, ⟨306, 0⟩, ⟨2805, 0⟩, ⟨7803, 0⟩], ⟨7578396, 0⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨698, 0⟩, ⟨110, 0⟩, ⟨110, 0⟩, ⟨2805, 0⟩, ⟨7803, 0⟩], ⟨7578396, 0⟩⟩, [32, 33], [34, 35]⟩,
      ⟨⟨![⟨918, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨3025, 0⟩, ⟨8415, 0⟩], ⟨8172780, 0⟩⟩, [32, 33], [36]⟩,
      ⟨⟨![⟨698, 0⟩, ⟨220, 0⟩, ⟨0, 0⟩, ⟨2805, 0⟩, ⟨7803, 0⟩], ⟨7578396, 0⟩⟩, [34], [35]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩], ⟨148596, 0⟩⟩, [34, 35], [36]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 0, 0, 0, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 0, 0, 0, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 0, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 13, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [13, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 17, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [21, 22, 22, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26], [22, 22, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26], [27, 21, 21, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26], [21, 21, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26], [28, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26], [24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26], [29, 30, 31, 31, 31, 21, 21, 21, 21, 21], [30, 31, 31, 31, 21, 21, 21, 21, 21], [31, 31, 31, 21, 21, 21, 21, 21], [32, 33, 34, 34, 34, 34, 34], [33, 34, 34, 34, 34, 34], [34, 34, 34, 34, 34], [35, 36, 36, 37], [36, 36, 37], [38, 39], [39], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨3, by decide⟩],
    161390602950985728260058146049082151750531927864163637545666302837839226208778707814762718839961936634174736399010365440⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_misc : w150D6Packet0518Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_vertices01 : sliceAll w150D6Packet0518Packet.geometry.vertices (fastVertexTest w150D6Packet0518Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_vertices02 : sliceAll w150D6Packet0518Packet.geometry.vertices (fastVertexTest w150D6Packet0518Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_vertices03 : sliceAll w150D6Packet0518Packet.geometry.vertices (fastVertexTest w150D6Packet0518Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_vertices04 : sliceAll w150D6Packet0518Packet.geometry.vertices (fastVertexTest w150D6Packet0518Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_vertices05 : sliceAll w150D6Packet0518Packet.geometry.vertices (fastVertexTest w150D6Packet0518Packet witness150Geometry) 16 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_vertices_all : sliceLedger w150D6Packet0518Packet.geometry.vertices (fastVertexTest w150D6Packet0518Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0518_vertices01, w150D6Packet0518_vertices02, w150D6Packet0518_vertices03, w150D6Packet0518_vertices04, w150D6Packet0518_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_vertices_all_standard : sliceLedger w150D6Packet0518Packet.geometry.vertices (w150D6Packet0518Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0518_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes01 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes02 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes03 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes04 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes05 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes06 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes07 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes08 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes09 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes10 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes11 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes12 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes13 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes14 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 39 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_planes_all : sliceLedger w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0518_planes01, w150D6Packet0518_planes02, w150D6Packet0518_planes03, w150D6Packet0518_planes04, w150D6Packet0518_planes05, w150D6Packet0518_planes06, w150D6Packet0518_planes07, w150D6Packet0518_planes08, w150D6Packet0518_planes09, w150D6Packet0518_planes10, w150D6Packet0518_planes11, w150D6Packet0518_planes12, w150D6Packet0518_planes13, w150D6Packet0518_planes14] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_pairs01 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_pairs02 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_pairs03 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_pairs04 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_pairs05 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_pairs06 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_pairs07 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_pairs08 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_pairs09 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_pairs10 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 36 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_pairs_all : sliceLedger (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0518_pairs01, w150D6Packet0518_pairs02, w150D6Packet0518_pairs03, w150D6Packet0518_pairs04, w150D6Packet0518_pairs05, w150D6Packet0518_pairs06, w150D6Packet0518_pairs07, w150D6Packet0518_pairs08, w150D6Packet0518_pairs09, w150D6Packet0518_pairs10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes01 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes02 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes03 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes04 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes05 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes06 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes07 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes08 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes09 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes10 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes11 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes12 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes13 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volumes_all : sliceLedger (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0518_volumes01, w150D6Packet0518_volumes02, w150D6Packet0518_volumes03, w150D6Packet0518_volumes04, w150D6Packet0518_volumes05, w150D6Packet0518_volumes06, w150D6Packet0518_volumes07, w150D6Packet0518_volumes08, w150D6Packet0518_volumes09, w150D6Packet0518_volumes10, w150D6Packet0518_volumes11, w150D6Packet0518_volumes12, w150D6Packet0518_volumes13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0518 : List (ChamberPacket 5) := [w150D6Packet0518Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_checked : w150D6Packet0518.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0518_misc w150D6Packet0518_vertices_all_standard w150D6Packet0518_planes_all w150D6Packet0518_pairs_all w150D6Packet0518_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0518_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0518) 32651735040000000000000 59356684800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0519Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7336, 7376, 8172, 10600, 10784, 13332], 16⟩, [⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 456, 456, 668, 676, 888], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 4, 5, 6], ![0, 1, 3, 4, 7, 6], ![0, 1, 3, 7, 6, 8], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 3, 4, 5, 6], ![0, 9, 3, 4, 7, 6], ![0, 9, 3, 7, 6, 8], ![0, 9, 11, 12, 5, 6], ![0, 9, 11, 12, 13, 6], ![0, 9, 11, 4, 5, 6], ![0, 9, 11, 4, 7, 6], ![0, 9, 11, 14, 13, 6], ![0, 9, 11, 14, 7, 6], ![0, 15, 10, 3, 4, 5], ![0, 15, 10, 11, 12, 5], ![0, 15, 10, 11, 4, 5], ![0, 15, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨64524, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩], ⟨0, 38076⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨64524, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨44916, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [4, 7, 8, 9, 16], [5, 6, 10, 11, 12, 13, 14, 15, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨22980, 0⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [5, 10, 11, 14, 17], [6, 12, 13, 15, 18]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨106, 0⟩], ⟨76152, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨106, 0⟩], ⟨56544, 0⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 28⟩], ⟨0, 8604⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨11556, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 13⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨38, 0⟩], ⟨45960, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 24⟩], ⟨0, 5916⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [9, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [10, 11, 5, 5, 5, 5, 5, 5, 8, 8, 8, 8], [11, 5, 5, 5, 5, 5, 5, 8, 8, 8, 8], [5, 5, 5, 5, 5, 5, 8, 8, 8, 8], [12, 9, 9, 13, 13, 8, 8, 8, 8], [9, 9, 13, 13, 8, 8, 8, 8], [14, 15, 15, 8, 8, 8, 8], [15, 15, 8, 8, 8, 8], [9, 8, 8, 8, 8], [8, 8, 8, 8], [5, 5, 16], [9, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨12, by decide⟩],
    161390602950985728260058146049082151750531927864163637545666302837839226209536933151512757333016625570457302509719388160⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_misc : w150D6Packet0519Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_vertices01 : sliceAll w150D6Packet0519Packet.geometry.vertices (fastVertexTest w150D6Packet0519Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_vertices02 : sliceAll w150D6Packet0519Packet.geometry.vertices (fastVertexTest w150D6Packet0519Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_vertices03 : sliceAll w150D6Packet0519Packet.geometry.vertices (fastVertexTest w150D6Packet0519Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_vertices04 : sliceAll w150D6Packet0519Packet.geometry.vertices (fastVertexTest w150D6Packet0519Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_vertices_all : sliceLedger w150D6Packet0519Packet.geometry.vertices (fastVertexTest w150D6Packet0519Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0519_vertices01, w150D6Packet0519_vertices02, w150D6Packet0519_vertices03, w150D6Packet0519_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_vertices_all_standard : sliceLedger w150D6Packet0519Packet.geometry.vertices (w150D6Packet0519Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0519_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_planes01 : sliceAll w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_planes02 : sliceAll w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_planes03 : sliceAll w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_planes04 : sliceAll w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_planes05 : sliceAll w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_planes06 : sliceAll w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 15 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_planes_all : sliceLedger w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0519_planes01, w150D6Packet0519_planes02, w150D6Packet0519_planes03, w150D6Packet0519_planes04, w150D6Packet0519_planes05, w150D6Packet0519_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_pairs01 : sliceAll (List.range w150D6Packet0519Packet.geometry.faces.length) w150D6Packet0519Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_pairs02 : sliceAll (List.range w150D6Packet0519Packet.geometry.faces.length) w150D6Packet0519Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_pairs03 : sliceAll (List.range w150D6Packet0519Packet.geometry.faces.length) w150D6Packet0519Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_pairs04 : sliceAll (List.range w150D6Packet0519Packet.geometry.faces.length) w150D6Packet0519Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_pairs05 : sliceAll (List.range w150D6Packet0519Packet.geometry.faces.length) w150D6Packet0519Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_pairs_all : sliceLedger (List.range w150D6Packet0519Packet.geometry.faces.length) w150D6Packet0519Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0519_pairs01, w150D6Packet0519_pairs02, w150D6Packet0519_pairs03, w150D6Packet0519_pairs04, w150D6Packet0519_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_volumes01 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_volumes02 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_volumes03 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_volumes04 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_volumes05 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_volumes06 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_volumes07 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_volumes_all : sliceLedger (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0519_volumes01, w150D6Packet0519_volumes02, w150D6Packet0519_volumes03, w150D6Packet0519_volumes04, w150D6Packet0519_volumes05, w150D6Packet0519_volumes06, w150D6Packet0519_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0519 : List (ChamberPacket 5) := [w150D6Packet0519Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_checked : w150D6Packet0519.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0519_misc w150D6Packet0519_vertices_all_standard w150D6Packet0519_planes_all w150D6Packet0519_pairs_all w150D6Packet0519_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0519_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0519) 32651735040000000000000 3527193600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0520 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4580, 4600, 4620, 6620, 6740, 8840], 10⟩, [⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 456, 456, 668, 676, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨17, by decide⟩],
    161390602950985728260058146049082151750531927864163637545666302837839226209537107376083971816402601964802741263002501120⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0520_fast : w150D6Packet0520.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0520_checked : w150D6Packet0520.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0520_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0520_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0520) 32651735040000000000000 97228800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0521Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7328, 7940, 9100, 10592, 10848, 11792], 16⟩, [⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![456, 558, 558, 668, 676, 684], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![456, 507, 507, 668, 676, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![456, 558, 558, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 5, 6], ![0, 1, 8, 2, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 4, 6, 7], ![0, 9, 2, 4, 5, 6], ![0, 9, 4, 10, 11, 12], ![0, 9, 4, 10, 13, 11], ![0, 9, 4, 6, 11, 12], ![0, 9, 4, 6, 7, 12], ![0, 9, 4, 5, 13, 11], ![0, 9, 4, 5, 6, 11], ![0, 9, 3, 4, 10, 13], ![0, 9, 3, 4, 5, 13], ![0, 9, 3, 14, 10, 13], ![0, 15, 8, 2, 6, 7], ![0, 15, 9, 2, 6, 7], ![0, 15, 9, 6, 11, 12], ![0, 15, 9, 6, 7, 12]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 23220⟩⟩, [0, 4], [1, 2, 5, 6]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [3, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨99000, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨56880, 0⟩⟩, [1, 5, 7, 9, 10], [2, 6, 8, 11, 12]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨30048, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨76488, 0⟩⟩, [4, 5, 6], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 1849⟩, ⟨0, 16⟩, ⟨360, 0⟩, ⟨0, 2021⟩, ⟨0, 2021⟩], ⟨0, 3367416⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 19608⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨23220, 0⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 1849⟩, ⟨0, 16⟩, ⟨360, 0⟩, ⟨0, 6815⟩, ⟨0, 2021⟩], ⟨0, 6531456⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 76488⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 42828⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨23220, 0⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨88656, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨54180, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 33660⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [0, 0, 5, 5, 5, 5, 5, 5, 6, 6, 6, 1, 1, 1, 1], [4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 1, 1, 1, 1], [5, 5, 5, 5, 5, 5, 6, 6, 6, 1, 1, 1, 1], [4, 7, 7, 8, 8, 9, 9, 9, 1, 1, 1, 1], [7, 7, 8, 8, 9, 9, 9, 1, 1, 1, 1], [10, 4, 4, 9, 9, 9, 1, 1, 1, 1], [4, 4, 9, 9, 9, 1, 1, 1, 1], [11, 9, 9, 9, 1, 1, 1, 1], [9, 9, 9, 1, 1, 1, 1], [12, 13, 1, 1, 1, 1], [13, 1, 1, 1, 1], [1, 1, 1, 1], [14, 14, 14], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨8, by decide⟩],
    161390602950985728260058146049066237407203956890372688881953077948253804447950313462752835649926982618514613801599369216⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_misc : w150D6Packet0521Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_vertices01 : sliceAll w150D6Packet0521Packet.geometry.vertices (fastVertexTest w150D6Packet0521Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_vertices02 : sliceAll w150D6Packet0521Packet.geometry.vertices (fastVertexTest w150D6Packet0521Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_vertices03 : sliceAll w150D6Packet0521Packet.geometry.vertices (fastVertexTest w150D6Packet0521Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_vertices04 : sliceAll w150D6Packet0521Packet.geometry.vertices (fastVertexTest w150D6Packet0521Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_vertices_all : sliceLedger w150D6Packet0521Packet.geometry.vertices (fastVertexTest w150D6Packet0521Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0521_vertices01, w150D6Packet0521_vertices02, w150D6Packet0521_vertices03, w150D6Packet0521_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_vertices_all_standard : sliceLedger w150D6Packet0521Packet.geometry.vertices (w150D6Packet0521Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0521_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_planes01 : sliceAll w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_planes02 : sliceAll w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_planes03 : sliceAll w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_planes04 : sliceAll w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_planes05 : sliceAll w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_planes06 : sliceAll w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 15 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_planes_all : sliceLedger w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0521_planes01, w150D6Packet0521_planes02, w150D6Packet0521_planes03, w150D6Packet0521_planes04, w150D6Packet0521_planes05, w150D6Packet0521_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_pairs01 : sliceAll (List.range w150D6Packet0521Packet.geometry.faces.length) w150D6Packet0521Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_pairs02 : sliceAll (List.range w150D6Packet0521Packet.geometry.faces.length) w150D6Packet0521Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_pairs03 : sliceAll (List.range w150D6Packet0521Packet.geometry.faces.length) w150D6Packet0521Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_pairs04 : sliceAll (List.range w150D6Packet0521Packet.geometry.faces.length) w150D6Packet0521Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_pairs05 : sliceAll (List.range w150D6Packet0521Packet.geometry.faces.length) w150D6Packet0521Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_pairs_all : sliceLedger (List.range w150D6Packet0521Packet.geometry.faces.length) w150D6Packet0521Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0521_pairs01, w150D6Packet0521_pairs02, w150D6Packet0521_pairs03, w150D6Packet0521_pairs04, w150D6Packet0521_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_volumes01 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_volumes02 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_volumes03 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_volumes04 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_volumes05 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_volumes06 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_volumes07 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_volumes_all : sliceLedger (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0521_volumes01, w150D6Packet0521_volumes02, w150D6Packet0521_volumes03, w150D6Packet0521_volumes04, w150D6Packet0521_volumes05, w150D6Packet0521_volumes06, w150D6Packet0521_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0521 : List (ChamberPacket 5) := [w150D6Packet0521Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_checked : w150D6Packet0521.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0521_misc w150D6Packet0521_vertices_all_standard w150D6Packet0521_planes_all w150D6Packet0521_pairs_all w150D6Packet0521_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0521_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0521) 32651735040000000000000 32754585600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0522Packet : ChamberPacket 5 :=
  ⟨⟨⟨![14648, 15340, 16724, 20648, 21314, 22926], 31⟩, [⟨![456, 456, 456, 672, 780, 780], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 668, 676, 684], 1⟩, ⟨![456, 507, 507, 668, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![524, 524, 524, 660, 684, 684], 1⟩, ⟨![524, 524, 524, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩, ⟨![524, 524, 524, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 672, 678, 678], 1⟩, ⟨![524, 524, 524, 672, 678, 678], 1⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![1478, 1478, 1478, 1980, 2028, 2358], 3⟩, ⟨![456, 505, 505, 672, 676, 786], 1⟩, ⟨![456, 456, 554, 672, 676, 786], 1⟩, ⟨![1466, 1466, 1466, 2016, 2028, 2358], 3⟩, ⟨![456, 456, 456, 672, 774, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 3, 6], ![0, 1, 3, 4, 5, 8], ![0, 1, 3, 4, 9, 8], ![0, 1, 3, 6, 4, 9], ![0, 1, 3, 6, 10, 9], ![0, 1, 3, 11, 9, 8], ![0, 1, 3, 11, 10, 9], ![0, 1, 7, 3, 6, 10], ![0, 1, 7, 3, 11, 10], ![0, 1, 7, 12, 11, 10], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 4, 5, 8], ![0, 13, 1, 4, 9, 8], ![0, 13, 14, 1, 2, 5], ![0, 13, 14, 1, 5, 8], ![0, 13, 14, 15, 5, 8], ![0, 13, 16, 4, 5, 8], ![0, 13, 16, 4, 9, 8], ![0, 13, 16, 15, 5, 8], ![0, 13, 16, 17, 9, 8], ![0, 13, 16, 17, 15, 8], ![0, 13, 16, 17, 15, 18], ![0, 13, 19, 1, 9, 8], ![0, 13, 19, 14, 1, 8], ![0, 13, 19, 14, 15, 8], ![0, 13, 19, 17, 9, 8], ![0, 13, 19, 17, 15, 8], ![0, 13, 19, 17, 15, 18], ![0, 13, 19, 14, 15, 18], ![0, 13, 19, 14, 20, 18], ![0, 21, 14, 1, 2, 5], ![0, 21, 14, 1, 5, 8], ![0, 21, 14, 15, 5, 8], ![0, 21, 1, 2, 3, 5], ![0, 21, 1, 2, 7, 3], ![0, 21, 1, 3, 5, 8], ![0, 21, 1, 3, 11, 8], ![0, 21, 1, 7, 3, 11], ![0, 21, 1, 7, 12, 11], ![0, 21, 22, 15, 5, 8], ![0, 21, 22, 3, 5, 8], ![0, 21, 22, 3, 11, 8], ![0, 22, 16, 4, 5, 8], ![0, 22, 16, 4, 9, 8], ![0, 22, 16, 15, 5, 8], ![0, 22, 16, 17, 9, 8], ![0, 22, 16, 17, 15, 8], ![0, 22, 16, 17, 15, 18], ![0, 22, 23, 16, 4, 9], ![0, 22, 23, 16, 17, 9], ![0, 22, 23, 6, 4, 9], ![0, 22, 23, 6, 10, 9], ![0, 22, 23, 24, 16, 4], ![0, 22, 23, 24, 6, 4], ![0, 22, 3, 4, 5, 8], ![0, 22, 3, 4, 9, 8], ![0, 22, 3, 6, 4, 9], ![0, 22, 3, 6, 10, 9], ![0, 22, 3, 11, 9, 8], ![0, 22, 3, 11, 10, 9], ![0, 22, 25, 16, 17, 18], ![0, 22, 25, 23, 16, 17], ![0, 22, 25, 23, 24, 16], ![0, 21, 7, 3, 6, 10], ![0, 21, 7, 3, 11, 10], ![0, 21, 7, 12, 11, 10], ![0, 21, 22, 3, 6, 10], ![0, 21, 22, 3, 11, 10], ![0, 21, 22, 23, 6, 10], ![0, 21, 22, 23, 24, 6], ![0, 21, 22, 25, 23, 24], ![0, 21, 26, 25, 23, 24]], [
      ⟨⟨![⟨0, 527⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 68⟩, ⟨0, 68⟩], ⟨0, 371880⟩⟩, [0, 3, 4, 7], [1, 5, 6, 8]⟩,
      ⟨⟨![⟨0, 476⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 476⟩, ⟨0, 17⟩], ⟨0, 583020⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8], [2, 9, 10, 11]⟩,
      ⟨⟨![⟨406, 0⟩, ⟨36, 0⟩, ⟨0, 0⟩, ⟨442, 0⟩, ⟨0, 17⟩], ⟨485316, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 0⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 48852⟩⟩, [0, 1, 2, 5], [6, 9, 10, 11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨44748, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨1, 0⟩], ⟨0, 4140⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨0, 1⟩], ⟨28548, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 48852⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [65, 66, 67, 68, 69, 70, 71, 72, 73]⟩,
      ⟨⟨![⟨0, 4633⟩, ⟨72, 0⟩, ⟨0, 1620⟩, ⟨17714, 0⟩, ⟨0, 3859⟩], ⟨6075252, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 1118⟩, ⟨36, 0⟩, ⟨0, 810⟩, ⟨0, 731⟩, ⟨0, 731⟩], ⟨0, 1924164⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨19608, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 89⟩, ⟨0, 0⟩, ⟨0, 72⟩, ⟨0, 476⟩, ⟨0, 17⟩], ⟨0, 406548⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 476⟩, ⟨0, 0⟩, ⟨0, 72⟩, ⟨0, 476⟩, ⟨0, 17⟩], ⟨0, 583020⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 34⟩], ⟨0, 30600⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [12, 13, 14, 24], [15, 16, 17, 25, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1800⟩⟩, [12, 13, 14, 24], [18, 19, 20, 21, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨89496, 0⟩⟩, [12, 13, 14], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12792⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 75348⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 35⟩, ⟨0, 35⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 97248⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [65, 66, 67, 68, 69, 70, 71, 72, 73]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 34⟩], ⟨0, 51120⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 37⟩, ⟨0, 45⟩, ⟨23, 0⟩, ⟨0, 90⟩], ⟨0, 110832⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨23, 0⟩, ⟨0, 90⟩], ⟨0, 110832⟩⟩, [15, 16, 25], [17, 26]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 8112⟩⟩, [15, 16, 17, 25, 26], [18, 19, 20, 21, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12792, 0⟩⟩, [15, 16, 17, 20], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 20520⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2712, 0⟩⟩, [18, 19, 21, 27], [20, 22, 28]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨58896, 0⟩⟩, [18, 19], [21, 22, 23]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨150696, 0⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨19632, 0⟩⟩, [21, 27], [23, 29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12792, 0⟩⟩, [22, 25, 26, 28], [23, 29, 30, 31]⟩,
      ⟨⟨![⟨54, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨89496, 0⟩⟩, [24], [30, 31]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨50232, 0⟩⟩, [27, 28, 29], [30, 31]⟩,
      ⟨⟨![⟨54, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨68, 0⟩, ⟨102, 0⟩], ⟨196392, 0⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 41⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 90⟩], ⟨0, 162000⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 90⟩], ⟨0, 162000⟩⟩, [32, 33], [34]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4512⟩⟩, [32, 33, 34], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 102⟩], ⟨0, 189072⟩⟩, [32, 33, 34], [41, 42, 43]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨0, 3⟩], ⟨15132, 0⟩⟩, [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4968⟩⟩, [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], [65, 66, 67, 68, 69, 70, 71, 72, 73]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 39480⟩⟩, [35, 37, 38], [36, 39, 40]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨29544, 0⟩⟩, [35, 36], [37, 38]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4968⟩⟩, [35, 36], [39, 40]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨29544, 0⟩⟩, [35, 36, 37, 38, 39, 40], [41, 42, 43]⟩,
      ⟨⟨![⟨0, 129⟩, ⟨4, 0⟩, ⟨0, 90⟩, ⟨0, 43⟩, ⟨0, 86⟩], ⟨0, 194016⟩⟩, [37], [38]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 39480⟩⟩, [39], [40]⟩,
      ⟨⟨![⟨0, 184⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 45⟩, ⟨0, 90⟩], ⟨0, 223560⟩⟩, [41], [42, 43]⟩,
      ⟨⟨![⟨0, 184⟩, ⟨4, 0⟩, ⟨0, 90⟩, ⟨0, 45⟩, ⟨0, 90⟩], ⟨0, 223560⟩⟩, [42], [43]⟩,
      ⟨⟨![⟨0, 81328⟩, ⟨0, 16562⟩, ⟨0, 21450⟩, ⟨0, 0⟩, ⟨0, 42075⟩], ⟨0, 87237540⟩⟩, [44], [45]⟩,
      ⟨⟨![⟨4784, 0⟩, ⟨1118, 0⟩, ⟨1118, 0⟩, ⟨2444, 0⟩, ⟨2193, 0⟩], ⟨6554028, 0⟩⟩, [44, 45, 47], [46, 48]⟩,
      ⟨⟨![⟨40664, 0⟩, ⟨10114, 0⟩, ⟨8892, 0⟩, ⟨31161, 0⟩, ⟨17442, 0⟩], ⟨61754472, 0⟩⟩, [44, 45], [47, 48, 49]⟩,
      ⟨⟨![⟨0, 5096⟩, ⟨0, 1430⟩, ⟨0, 1430⟩, ⟨0, 0⟩, ⟨0, 2805⟩], ⟨0, 5815836⟩⟩, [44, 45, 46, 47, 48, 49], [50, 51, 52, 53, 54, 55]⟩,
      ⟨⟨![⟨0, 2392⟩, ⟨0, 559⟩, ⟨0, 559⟩, ⟨0, 1833⟩, ⟨0, 1026⟩], ⟨0, 3632616⟩⟩, [44, 45, 46, 47, 48, 49], [56, 57, 58, 59, 60, 61]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨0, 78⟩, ⟨0, 78⟩, ⟨611, 0⟩, ⟨0, 153⟩], ⟨184548, 0⟩⟩, [44, 45, 46, 47, 48, 49], [62, 63, 64]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 49⟩], ⟨0, 144300⟩⟩, [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨26, 0⟩, ⟨0, 26⟩, ⟨442, 0⟩, ⟨0, 51⟩], ⟨257244, 0⟩⟩, [46], [47, 48, 49]⟩,
      ⟨⟨![⟨13962, 0⟩, ⟨2964, 0⟩, ⟨2964, 0⟩, ⟨10387, 0⟩, ⟨5814, 0⟩], ⟨20584824, 0⟩⟩, [47], [49]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨0, 26⟩, ⟨0, 26⟩, ⟨442, 0⟩, ⟨0, 51⟩], ⟨257244, 0⟩⟩, [48], [49]⟩,
      ⟨⟨![⟨1363128, 0⟩, ⟨221650, 0⟩, ⟨70070, 0⟩, ⟨3865290, 0⟩, ⟨137445, 0⟩], ⟨3459292668, 0⟩⟩, [50], [51]⟩,
      ⟨⟨![⟨0, 26728⟩, ⟨0, 2860⟩, ⟨0, 2860⟩, ⟨0, 75790⟩, ⟨0, 2695⟩], ⟨0, 67829268⟩⟩, [50, 51, 54], [52, 53, 55]⟩,
      ⟨⟨![⟨0, 98124⟩, ⟨0, 221650⟩, ⟨0, 70070⟩, ⟨0, 0⟩, ⟨0, 137445⟩], ⟨0, 284975964⟩⟩, [50, 51], [54, 55]⟩,
      ⟨⟨![⟨0, 312⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1430⟩, ⟨55, 0⟩], ⟨0, 1060332⟩⟩, [50, 51, 52, 53, 54, 55], [56, 57, 58, 59, 60, 61]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨45168, 0⟩⟩, [50, 51, 52, 53, 54, 55], [62, 63, 64]⟩,
      ⟨⟨![⟨0, 26728⟩, ⟨0, 0⟩, ⟨0, 5720⟩, ⟨0, 75790⟩, ⟨0, 2695⟩], ⟨0, 67829268⟩⟩, [52], [53]⟩,
      ⟨⟨![⟨21008, 0⟩, ⟨0, 5720⟩, ⟨0, 0⟩, ⟨70070, 0⟩, ⟨0, 2695⟩], ⟨51956268, 0⟩⟩, [52, 53], [54, 55]⟩,
      ⟨⟨![⟨0, 9568⟩, ⟨208, 0⟩, ⟨0, 4680⟩, ⟨54990, 0⟩, ⟨0, 11295⟩], ⟨21740940, 0⟩⟩, [56], [57]⟩,
      ⟨⟨![⟨0, 104⟩, ⟨0, 104⟩, ⟨0, 104⟩, ⟨1222, 0⟩, ⟨0, 251⟩], ⟨483132, 0⟩⟩, [56, 57, 60], [58, 59, 61]⟩,
      ⟨⟨![⟨0, 2392⟩, ⟨52, 0⟩, ⟨0, 1170⟩, ⟨0, 1833⟩, ⟨0, 1026⟩], ⟨0, 3632616⟩⟩, [56, 57], [60, 61]⟩,
      ⟨⟨![⟨234, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨793, 0⟩, ⟨0, 9⟩], ⟨632580, 0⟩⟩, [56, 57, 58, 59, 60, 61], [62, 63, 64]⟩,
      ⟨⟨![⟨0, 104⟩, ⟨0, 0⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 49⟩], ⟨0, 144300⟩⟩, [58], [59]⟩,
      ⟨⟨![⟨0, 312⟩, ⟨104, 0⟩, ⟨0, 104⟩, ⟨0, 1430⟩, ⟨55, 0⟩], ⟨0, 1060332⟩⟩, [58, 59], [60, 61]⟩,
      ⟨⟨![⟨0, 5408⟩, ⟨0, 1274⟩, ⟨0, 1274⟩, ⟨0, 2652⟩, ⟨0, 2499⟩], ⟨0, 7359300⟩⟩, [62], [63, 64]⟩,
      ⟨⟨![⟨0, 2652⟩, ⟨0, 4030⟩, ⟨0, 1274⟩, ⟨0, 2652⟩, ⟨0, 2499⟩], ⟨0, 7359300⟩⟩, [63], [64]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨110, 0⟩, ⟨102, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨253368, 0⟩⟩, [65, 68], [66, 69]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨110, 0⟩, ⟨102, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨233760, 0⟩⟩, [65, 66], [67]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 106⟩, ⟨0, 106⟩, ⟨0, 51⟩, ⟨0, 102⟩], ⟨0, 233760⟩⟩, [65, 66, 67], [68, 69, 70, 71, 72]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 17⟩, ⟨0, 34⟩], ⟨0, 86280⟩⟩, [65, 66, 67], [73]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 106⟩, ⟨0, 106⟩, ⟨0, 51⟩, ⟨0, 102⟩], ⟨0, 253368⟩⟩, [68, 69], [70, 71]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 116⟩, ⟨0, 116⟩, ⟨0, 55⟩, ⟨0, 110⟩], ⟨0, 273240⟩⟩, [68, 69], [72]⟩,
      ⟨⟨![⟨0, 104⟩, ⟨0, 104⟩, ⟨0, 104⟩, ⟨0, 49⟩, ⟨0, 98⟩], ⟨0, 251640⟩⟩, [68, 69, 70, 71, 72], [73]⟩,
      ⟨⟨![⟨0, 4386⟩, ⟨0, 5414⟩, ⟨0, 5194⟩, ⟨0, 2499⟩, ⟨0, 4998⟩], ⟨0, 12415032⟩⟩, [70], [71]⟩,
      ⟨⟨![⟨0, 86⟩, ⟨0, 104⟩, ⟨0, 104⟩, ⟨0, 49⟩, ⟨0, 98⟩], ⟨0, 243432⟩⟩, [70, 71], [72]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 0, 0, 9, 9, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 9, 9, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 10, 10, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [21, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [25, 26, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [26, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [24, 24, 24, 28, 28, 28, 28, 28, 28, 28, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [26, 29, 28, 28, 28, 28, 28, 28, 28, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [30, 28, 28, 28, 28, 28, 28, 28, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [28, 28, 28, 28, 28, 28, 28, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [14, 14, 15, 15, 15, 31, 31, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [22, 23, 23, 23, 30, 30, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [23, 23, 23, 30, 30, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [26, 29, 32, 32, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [30, 32, 32, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [32, 32, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [33, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [34, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39], [35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39], [36, 36, 36, 36, 36, 36, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39], [40, 41, 41, 42, 42, 43, 43, 43, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39], [41, 41, 42, 42, 43, 43, 43, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39], [44, 40, 40, 43, 43, 43, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39], [40, 40, 43, 43, 43, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39], [45, 43, 43, 43, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39], [43, 43, 43, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39], [46, 46, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39], [47, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39], [38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39], [48, 49, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54], [49, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54], [55, 55, 55, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54], [49, 56, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54], [57, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54], [51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54], [58, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 62, 62, 62, 54, 54, 54, 54, 54, 54, 54, 54, 54], [59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 62, 62, 62, 54, 54, 54, 54, 54, 54, 54, 54, 54], [63, 64, 64, 61, 61, 61, 61, 61, 61, 62, 62, 62, 54, 54, 54, 54, 54, 54, 54, 54, 54], [64, 64, 61, 61, 61, 61, 61, 61, 62, 62, 62, 54, 54, 54, 54, 54, 54, 54, 54, 54], [59, 61, 61, 61, 61, 61, 61, 62, 62, 62, 54, 54, 54, 54, 54, 54, 54, 54, 54], [61, 61, 61, 61, 61, 61, 62, 62, 62, 54, 54, 54, 54, 54, 54, 54, 54, 54], [65, 66, 66, 67, 67, 68, 68, 68, 54, 54, 54, 54, 54, 54, 54, 54, 54], [66, 66, 67, 67, 68, 68, 68, 54, 54, 54, 54, 54, 54, 54, 54, 54], [69, 70, 70, 68, 68, 68, 54, 54, 54, 54, 54, 54, 54, 54, 54], [70, 70, 68, 68, 68, 54, 54, 54, 54, 54, 54, 54, 54, 54], [66, 68, 68, 68, 54, 54, 54, 54, 54, 54, 54, 54, 54], [68, 68, 68, 54, 54, 54, 54, 54, 54, 54, 54, 54], [71, 71, 54, 54, 54, 54, 54, 54, 54, 54, 54], [72, 54, 54, 54, 54, 54, 54, 54, 54, 54], [54, 54, 54, 54, 54, 54, 54, 54, 54], [73, 74, 75, 75, 75, 75, 75, 76], [74, 75, 75, 75, 75, 75, 76], [75, 75, 75, 75, 75, 76], [73, 77, 77, 78, 79], [77, 77, 78, 79], [80, 81, 79], [81, 79], [79], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0901 w150MassD6Chunk0901_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0901 w150MassD6Chunk0901_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0901 w150MassD6Chunk0901_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0901 w150MassD6Chunk0901_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0901 w150MassD6Chunk0901_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0902 w150MassD6Chunk0902_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0902 w150MassD6Chunk0902_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0902 w150MassD6Chunk0902_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0902 w150MassD6Chunk0902_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0902 w150MassD6Chunk0902_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0902 w150MassD6Chunk0902_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0902 w150MassD6Chunk0902_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0902 w150MassD6Chunk0902_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0903 w150MassD6Chunk0903_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0903 w150MassD6Chunk0903_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0903 w150MassD6Chunk0903_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0903 w150MassD6Chunk0903_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0903 w150MassD6Chunk0903_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0904 w150MassD6Chunk0904_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0904 w150MassD6Chunk0904_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0904 w150MassD6Chunk0904_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0904 w150MassD6Chunk0904_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0904 w150MassD6Chunk0904_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0905 w150MassD6Chunk0905_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0905 w150MassD6Chunk0905_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0905 w150MassD6Chunk0905_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0905 w150MassD6Chunk0905_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0905 w150MassD6Chunk0905_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0906 w150MassD6Chunk0906_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0906 w150MassD6Chunk0906_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0906 w150MassD6Chunk0906_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0906 w150MassD6Chunk0906_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0906 w150MassD6Chunk0906_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0907 w150MassD6Chunk0907_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0907 w150MassD6Chunk0907_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0907 w150MassD6Chunk0907_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0907 w150MassD6Chunk0907_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0907 w150MassD6Chunk0907_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0907 w150MassD6Chunk0907_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0907 w150MassD6Chunk0907_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0908 w150MassD6Chunk0908_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0908 w150MassD6Chunk0908_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0908 w150MassD6Chunk0908_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0908 w150MassD6Chunk0908_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0908 w150MassD6Chunk0908_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0909 w150MassD6Chunk0909_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0909 w150MassD6Chunk0909_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0909 w150MassD6Chunk0909_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0909 w150MassD6Chunk0909_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0909 w150MassD6Chunk0909_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0910 w150MassD6Chunk0910_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0910 w150MassD6Chunk0910_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0910 w150MassD6Chunk0910_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0910 w150MassD6Chunk0910_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0910 w150MassD6Chunk0910_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0911 w150MassD6Chunk0911_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0911 w150MassD6Chunk0911_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0911 w150MassD6Chunk0911_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0911 w150MassD6Chunk0911_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0911 w150MassD6Chunk0911_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0911 w150MassD6Chunk0911_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0911 w150MassD6Chunk0911_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0912 w150MassD6Chunk0912_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0912 w150MassD6Chunk0912_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0912 w150MassD6Chunk0912_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0912 w150MassD6Chunk0912_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0912 w150MassD6Chunk0912_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0912 w150MassD6Chunk0912_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0912 w150MassD6Chunk0912_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0912 w150MassD6Chunk0912_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0912 w150MassD6Chunk0912_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨1, by decide⟩],
    161390602950985728260058146049066237407203956890372688881953077948253804447236689616399855867854164662318541420495896576⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0523 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4576, 4592, 6066, 6616, 6776, 7374], 10⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 3], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 51⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨56880, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨23220, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨56880, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨6, by decide⟩],
    161390602950985728260058146049066237407203956890372688881953077948253804447994914953149894360908853598601107531204919296⟩,
  ⟨⟨⟨![4592, 5090, 6054, 6616, 6776, 6872], 10⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![456, 558, 558, 668, 676, 684], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 4, 8, 9], ![0, 6, 3, 4, 5, 9], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 73884⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 107544⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨11, by decide⟩],
    161390602950985728260058146049066237407203956890372682141966411160593855781196541707845167240640876983371493525713584128⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0523_fast : w150D6Packet0523.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0523_checked : w150D6Packet0523.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0523_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0523_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0523) 32651735040000000000000 1784217600 = true := by decide +kernel

end Goldbach.DS7.Finite

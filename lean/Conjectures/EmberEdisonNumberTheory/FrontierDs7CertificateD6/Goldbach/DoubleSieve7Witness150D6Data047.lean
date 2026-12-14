import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data020
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data021

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data047 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0025Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9576, 9684, 10620, 11259, 11673, 11988], 18⟩, [⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![558, 558, 558, 633, 633, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 4, 5, 7], ![0, 1, 8, 9, 4, 7], ![0, 1, 8, 9, 10, 7], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 3, 6, 5], ![0, 1, 11, 8, 4, 5], ![0, 1, 11, 8, 9, 4], ![0, 1, 11, 12, 3, 4], ![0, 1, 11, 12, 9, 4], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 4, 5, 7], ![0, 13, 14, 2, 6, 5], ![0, 13, 14, 2, 5, 7], ![0, 13, 14, 15, 2, 7], ![0, 16, 1, 2, 3, 4], ![0, 16, 1, 2, 4, 7], ![0, 16, 1, 12, 3, 4], ![0, 16, 1, 12, 9, 4], ![0, 16, 1, 9, 4, 7], ![0, 16, 1, 9, 10, 7], ![0, 16, 13, 2, 3, 4], ![0, 16, 13, 2, 4, 7], ![0, 16, 13, 15, 2, 7], ![0, 16, 17, 1, 2, 7], ![0, 16, 17, 1, 10, 7], ![0, 16, 17, 15, 2, 7]], [
      ⟨⟨![⟨15, 0⟩, ⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 5⟩], ⟨0, 16200⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21480, 0⟩⟩, [0, 1, 18], [2, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2940, 0⟩⟩, [0, 1, 2, 6, 7, 10, 18, 19, 20, 27], [3, 4, 5, 8, 9, 11, 21, 22, 23, 28]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨28, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨54960, 0⟩⟩, [0, 1, 2, 18, 19], [6, 7, 8, 9, 10, 11, 20, 21]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 27, 28], [12, 13, 14, 15, 16, 17, 24, 25, 26, 29]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨22, 0⟩, ⟨11, 0⟩, ⟨24, 0⟩, ⟨16, 0⟩], ⟨48540, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨16740, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨22, 0⟩, ⟨11, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩], ⟨53820, 0⟩⟩, [4, 22], [5, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 9⟩], ⟨0, 35580⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨14, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨35580, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8160, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨32940, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 21⟩, ⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 7⟩], ⟨0, 26352⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [12, 13, 15, 24], [14, 16, 25]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 11⟩, ⟨0, 7⟩], ⟨0, 41976⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨7, 0⟩], ⟨26352, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21480, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨28992, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 2, 2, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 12, 12, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [1, 3, 3, 2, 2, 4, 4, 4, 18, 18, 18], [3, 3, 2, 2, 4, 4, 4, 18, 18, 18], [2, 19, 19, 4, 4, 4, 18, 18, 18], [19, 19, 4, 4, 4, 18, 18, 18], [8, 4, 4, 4, 18, 18, 18], [4, 4, 4, 18, 18, 18], [14, 17, 20, 20, 20], [17, 20, 20, 20], [20, 20, 20], [2, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558723664997312466132174284009510073396908680617693606450208393296669488058028838092800⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_misc : w150D6Packet0025Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_vertices01 : sliceAll w150D6Packet0025Packet.geometry.vertices (fastVertexTest w150D6Packet0025Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_vertices02 : sliceAll w150D6Packet0025Packet.geometry.vertices (fastVertexTest w150D6Packet0025Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_vertices03 : sliceAll w150D6Packet0025Packet.geometry.vertices (fastVertexTest w150D6Packet0025Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_vertices04 : sliceAll w150D6Packet0025Packet.geometry.vertices (fastVertexTest w150D6Packet0025Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_vertices05 : sliceAll w150D6Packet0025Packet.geometry.vertices (fastVertexTest w150D6Packet0025Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_vertices_all : sliceLedger w150D6Packet0025Packet.geometry.vertices (fastVertexTest w150D6Packet0025Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0025_vertices01, w150D6Packet0025_vertices02, w150D6Packet0025_vertices03, w150D6Packet0025_vertices04, w150D6Packet0025_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_vertices_all_standard : sliceLedger w150D6Packet0025Packet.geometry.vertices (w150D6Packet0025Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0025_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_planes01 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_planes02 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_planes03 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_planes04 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_planes05 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_planes06 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_planes07 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_planes_all : sliceLedger w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0025_planes01, w150D6Packet0025_planes02, w150D6Packet0025_planes03, w150D6Packet0025_planes04, w150D6Packet0025_planes05, w150D6Packet0025_planes06, w150D6Packet0025_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_pairs01 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_pairs02 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_pairs03 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_pairs04 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_pairs05 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_pairs06 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_pairs07 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_pairs08 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_pairs_all : sliceLedger (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0025_pairs01, w150D6Packet0025_pairs02, w150D6Packet0025_pairs03, w150D6Packet0025_pairs04, w150D6Packet0025_pairs05, w150D6Packet0025_pairs06, w150D6Packet0025_pairs07, w150D6Packet0025_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_volumes01 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_volumes02 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_volumes03 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_volumes04 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_volumes05 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_volumes06 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_volumes07 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_volumes08 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_volumes09 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_volumes10 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_volumes_all : sliceLedger (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0025_volumes01, w150D6Packet0025_volumes02, w150D6Packet0025_volumes03, w150D6Packet0025_volumes04, w150D6Packet0025_volumes05, w150D6Packet0025_volumes06, w150D6Packet0025_volumes07, w150D6Packet0025_volumes08, w150D6Packet0025_volumes09, w150D6Packet0025_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0025 : List (ChamberPacket 5) := [w150D6Packet0025Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_checked : w150D6Packet0025.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0025_misc w150D6Packet0025_vertices_all_standard w150D6Packet0025_planes_all w150D6Packet0025_pairs_all w150D6Packet0025_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0025_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0025) 32651735040000000000000 127678809600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0026 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7416, 7560, 8508, 8622, 8946, 9348], 14⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![558, 558, 608, 608, 608, 660], 1⟩, ⟨![558, 558, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 604, 604, 604, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 5, 7], ![0, 1, 8, 9, 6, 4], ![0, 1, 8, 9, 10, 6], ![0, 11, 1, 8, 9, 10], ![0, 11, 8, 6, 4, 5], ![0, 11, 8, 6, 5, 7], ![0, 11, 8, 9, 6, 4], ![0, 11, 8, 9, 10, 6], ![0, 11, 12, 8, 5, 7], ![0, 11, 13, 6, 4, 5], ![0, 11, 13, 6, 5, 7], ![0, 11, 13, 12, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 27⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 49284⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 0⟩⟩, [1, 13], [2, 14]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 40044⟩⟩, [7], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 179⟩, ⟨0, 263⟩, ⟨0, 0⟩, ⟨0, 476⟩, ⟨0, 238⟩], ⟨0, 680748⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨179, 0⟩, ⟨263, 0⟩, ⟨182, 0⟩, ⟨294, 0⟩, ⟨238, 0⟩], ⟨680748, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 27⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 14⟩], ⟨0, 40044⟩⟩, [8, 9, 10, 11], [12]⟩,
      ⟨⟨![⟨0, 179⟩, ⟨0, 263⟩, ⟨0, 182⟩, ⟨0, 266⟩, ⟨0, 266⟩], ⟨0, 680748⟩⟩, [8, 9, 10, 11], [13, 14, 15]⟩,
      ⟨⟨![⟨179, 0⟩, ⟨263, 0⟩, ⟨238, 0⟩, ⟨238, 0⟩, ⟨238, 0⟩], ⟨680748, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 16⟩], ⟨0, 40044⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 0⟩⟩, [13, 14], [15]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3], [7, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3], [8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 11, 12, 12, 12], [10, 10, 11, 12, 12, 12], [13, 11, 12, 12, 12], [11, 12, 12, 12], [14, 14, 14], [4, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558723664997312466132174284009510073396909438843030356488701447985605770624139547115520⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0026_fast : w150D6Packet0026.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0026_checked : w150D6Packet0026.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0026_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0026_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0026) 32651735040000000000000 201853296000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0027 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5220, 5976, 6012, 6048, 6084, 6660], 10⟩, [⟨![508, 608, 608, 608, 608, 660], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558723664997311582708641894804791078274462657979948661005219364493135583074402206482432⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0027_fast : w150D6Packet0027.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0027_checked : w150D6Packet0027.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0027_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0027_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0027) 32651735040000000000000 1157068800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0028Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8604, 9324, 9396, 9468, 10152, 10656], 16⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 6, 7, 4], ![0, 9, 1, 6, 3, 4], ![0, 9, 10, 1, 6, 7], ![0, 9, 10, 11, 1, 7], ![0, 9, 10, 11, 12, 7], ![0, 9, 13, 6, 7, 4], ![0, 9, 13, 6, 3, 4], ![0, 9, 13, 10, 6, 7], ![0, 9, 13, 10, 12, 7], ![0, 9, 13, 12, 7, 4], ![0, 9, 13, 12, 14, 4], ![0, 15, 2, 3, 4, 5], ![0, 15, 9, 2, 3, 4], ![0, 15, 9, 13, 3, 4], ![0, 15, 9, 13, 14, 4]], [
      ⟨⟨![⟨9, 0⟩, ⟨13, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨18, 0⟩], ⟨49860, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 9⟩], ⟨0, 29952⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩], ⟨49860, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 22⟩, ⟨0, 18⟩], ⟨0, 49860⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨56, 0⟩, ⟨21, 0⟩], ⟨64800, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨26, 0⟩, ⟨21, 0⟩], ⟨64800, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 43⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 56880⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 17⟩, ⟨13, 0⟩, ⟨0, 56⟩, ⟨0, 21⟩], ⟨0, 64800⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨4, 0⟩, ⟨26, 0⟩, ⟨21, 0⟩], ⟨64800, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨6, 0⟩], ⟨3960, 0⟩⟩, [8, 12], [9, 13]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 52⟩, ⟨0, 19⟩], ⟨0, 56688⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨24, 0⟩, ⟨19, 0⟩], ⟨56688, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 41⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 56880⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 10⟩], ⟨0, 50748⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨18720, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [9, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [10, 10, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8], [12, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8], [11, 11, 11, 11, 11, 11, 8, 8, 8, 8], [13, 14, 14, 15, 15, 8, 8, 8, 8], [14, 14, 15, 15, 8, 8, 8, 8], [12, 16, 16, 8, 8, 8, 8], [16, 16, 8, 8, 8, 8], [17, 8, 8, 8, 8], [8, 8, 8, 8], [18, 18, 18], [19, 19], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨26, by decide⟩],
    161390602950985728260060282036213558723664997311582708641894817345281745236019507620239851634697325340284956131020767232⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_misc : w150D6Packet0028Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_vertices01 : sliceAll w150D6Packet0028Packet.geometry.vertices (fastVertexTest w150D6Packet0028Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_vertices02 : sliceAll w150D6Packet0028Packet.geometry.vertices (fastVertexTest w150D6Packet0028Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_vertices03 : sliceAll w150D6Packet0028Packet.geometry.vertices (fastVertexTest w150D6Packet0028Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_vertices04 : sliceAll w150D6Packet0028Packet.geometry.vertices (fastVertexTest w150D6Packet0028Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_vertices_all : sliceLedger w150D6Packet0028Packet.geometry.vertices (fastVertexTest w150D6Packet0028Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0028_vertices01, w150D6Packet0028_vertices02, w150D6Packet0028_vertices03, w150D6Packet0028_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_vertices_all_standard : sliceLedger w150D6Packet0028Packet.geometry.vertices (w150D6Packet0028Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0028_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_planes01 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_planes02 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_planes03 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_planes04 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_planes05 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_planes06 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_planes07 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_planes_all : sliceLedger w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0028_planes01, w150D6Packet0028_planes02, w150D6Packet0028_planes03, w150D6Packet0028_planes04, w150D6Packet0028_planes05, w150D6Packet0028_planes06, w150D6Packet0028_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_pairs01 : sliceAll (List.range w150D6Packet0028Packet.geometry.faces.length) w150D6Packet0028Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_pairs02 : sliceAll (List.range w150D6Packet0028Packet.geometry.faces.length) w150D6Packet0028Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_pairs03 : sliceAll (List.range w150D6Packet0028Packet.geometry.faces.length) w150D6Packet0028Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_pairs04 : sliceAll (List.range w150D6Packet0028Packet.geometry.faces.length) w150D6Packet0028Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_pairs05 : sliceAll (List.range w150D6Packet0028Packet.geometry.faces.length) w150D6Packet0028Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_pairs_all : sliceLedger (List.range w150D6Packet0028Packet.geometry.faces.length) w150D6Packet0028Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0028_pairs01, w150D6Packet0028_pairs02, w150D6Packet0028_pairs03, w150D6Packet0028_pairs04, w150D6Packet0028_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_volumes01 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_volumes02 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_volumes03 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_volumes04 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_volumes05 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_volumes06 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_volumes07 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_volumes_all : sliceLedger (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0028_volumes01, w150D6Packet0028_volumes02, w150D6Packet0028_volumes03, w150D6Packet0028_volumes04, w150D6Packet0028_volumes05, w150D6Packet0028_volumes06, w150D6Packet0028_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0028 : List (ChamberPacket 5) := [w150D6Packet0028Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_checked : w150D6Packet0028.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0028_misc w150D6Packet0028_vertices_all_standard w150D6Packet0028_planes_all w150D6Packet0028_pairs_all w150D6Packet0028_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0028_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0028) 32651735040000000000000 17523993600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0029Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11520, 12036, 12156, 12582, 13302, 14004], 21⟩, [⟨![570, 570, 570, 615, 615, 660], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 6, 7], ![0, 1, 8, 9, 10, 7], ![0, 1, 11, 6, 3, 5], ![0, 1, 11, 6, 5, 7], ![0, 1, 11, 5, 10, 7], ![0, 1, 11, 5, 12, 10], ![0, 1, 11, 9, 6, 7], ![0, 1, 11, 9, 10, 7], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 5], ![0, 13, 2, 6, 5, 7], ![0, 13, 14, 6, 3, 5], ![0, 13, 14, 6, 5, 7], ![0, 13, 14, 15, 5, 7], ![0, 16, 8, 2, 6, 7], ![0, 16, 8, 9, 6, 7], ![0, 16, 8, 9, 10, 7], ![0, 16, 13, 2, 6, 7], ![0, 16, 13, 14, 6, 7], ![0, 16, 13, 14, 15, 7], ![0, 16, 17, 9, 6, 7], ![0, 16, 17, 9, 10, 7], ![0, 16, 17, 14, 6, 7], ![0, 16, 17, 14, 15, 7], ![0, 16, 17, 18, 10, 7], ![0, 16, 17, 18, 15, 7], ![0, 19, 11, 6, 3, 5], ![0, 19, 11, 6, 5, 7], ![0, 19, 11, 5, 10, 7], ![0, 19, 11, 5, 12, 10], ![0, 19, 11, 9, 6, 7], ![0, 19, 11, 9, 10, 7], ![0, 19, 14, 6, 3, 5], ![0, 19, 14, 6, 5, 7], ![0, 19, 14, 15, 5, 7], ![0, 19, 20, 5, 10, 7], ![0, 19, 20, 5, 12, 10], ![0, 19, 20, 15, 5, 7], ![0, 19, 20, 18, 10, 7], ![0, 19, 20, 18, 15, 7], ![0, 19, 17, 9, 6, 7], ![0, 19, 17, 9, 10, 7], ![0, 19, 17, 14, 6, 7], ![0, 19, 17, 14, 15, 7], ![0, 19, 17, 18, 10, 7], ![0, 19, 17, 18, 15, 7]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 23⟩], ⟨0, 68400⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 19⟩], ⟨0, 47700⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 24300⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1140⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 39, 40], [12, 13, 14, 15, 16, 17, 36, 37, 38, 41]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 15⟩, ⟨0, 19⟩], ⟨0, 51120⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 23⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 31140⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 23⟩], ⟨0, 68400⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨14, 0⟩, ⟨15, 0⟩, ⟨11, 0⟩], ⟨23400, 0⟩⟩, [3, 18], [4, 5, 19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [3, 4, 5, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨11, 0⟩], ⟨23400, 0⟩⟩, [4, 10, 19, 24, 34, 44], [5, 11, 20, 25, 35, 45]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 17⟩, ⟨0, 28⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 62520⟩⟩, [6, 30], [7, 31]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 24300⟩⟩, [6, 7, 30, 31], [8, 9, 32, 33]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 42960⟩⟩, [6, 7, 30, 31], [10, 11, 34, 35]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨22, 0⟩, ⟨11, 0⟩, ⟨26, 0⟩, ⟨18, 0⟩], ⟨52140, 0⟩⟩, [8, 32], [9, 33]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4740⟩⟩, [8, 9, 32, 33, 39, 40, 41, 42, 43], [10, 11, 34, 35, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 23⟩], ⟨0, 66120⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 39120⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 19⟩], ⟨0, 46560⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 22020⟩⟩, [12, 13, 14, 15, 16, 17], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 23⟩], ⟨0, 66120⟩⟩, [13, 15], [14, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 39120⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩], ⟨30600, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩], ⟨34200, 0⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨19800, 0⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [22, 26, 46], [23, 27, 47]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨27000, 0⟩⟩, [24, 25, 44, 45], [26, 27, 46, 47]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩], ⟨34200, 0⟩⟩, [24, 25, 44, 45], [28, 29, 48, 49]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨19800, 0⟩⟩, [26, 27, 46, 47], [28, 29, 48, 49]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨23400, 0⟩⟩, [28, 42, 48], [29, 43, 49]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 10⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 31140⟩⟩, [30, 31, 32, 33, 34, 35], [39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 46380⟩⟩, [30, 31, 32, 33, 34, 35], [44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 15⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 60240⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 36840⟩⟩, [36, 37], [38]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 22020⟩⟩, [36, 37, 38], [39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 41820⟩⟩, [36, 37, 38], [44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨41640, 0⟩⟩, [39], [40]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 41640⟩⟩, [39, 40], [42, 43]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 37080⟩⟩, [41], [42, 43]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 14, 14, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 14, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [7, 7, 21, 21, 21, 22, 22, 22, 22, 22, 22, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 21, 21, 21, 22, 22, 22, 22, 22, 22, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [21, 21, 21, 22, 22, 22, 22, 22, 22, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [23, 23, 24, 24, 24, 24, 24, 24, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [25, 24, 24, 24, 24, 24, 24, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [24, 24, 24, 24, 24, 24, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 26, 26, 27, 27, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [26, 26, 27, 27, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [25, 28, 28, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [28, 28, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [29, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 11, 11, 12, 12, 3, 3, 3, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31], [11, 11, 12, 12, 3, 3, 3, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31], [13, 14, 14, 3, 3, 3, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31], [14, 14, 3, 3, 3, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31], [9, 3, 3, 3, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31], [3, 3, 3, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31], [32, 33, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35], [33, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35], [34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35], [36, 3, 37, 37, 14, 14, 14, 14, 14, 14], [3, 37, 37, 14, 14, 14, 14, 14, 14], [38, 38, 14, 14, 14, 14, 14, 14], [29, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [9, 26, 26, 27, 27], [26, 26, 27, 27], [25, 28, 28], [28, 28], [29], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558723664997311582708641894817345281748159022782282045688042028305146623327309295255552⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_misc : w150D6Packet0029Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_vertices01 : sliceAll w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_vertices02 : sliceAll w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_vertices03 : sliceAll w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_vertices04 : sliceAll w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_vertices05 : sliceAll w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_vertices06 : sliceAll w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 20 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_vertices_all : sliceLedger w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0029_vertices01, w150D6Packet0029_vertices02, w150D6Packet0029_vertices03, w150D6Packet0029_vertices04, w150D6Packet0029_vertices05, w150D6Packet0029_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_vertices_all_standard : sliceLedger w150D6Packet0029Packet.geometry.vertices (w150D6Packet0029Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0029_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes01 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes02 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes03 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes04 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes05 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes06 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes07 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes08 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes09 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes10 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes11 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes12 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes13 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_planes_all : sliceLedger w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0029_planes01, w150D6Packet0029_planes02, w150D6Packet0029_planes03, w150D6Packet0029_planes04, w150D6Packet0029_planes05, w150D6Packet0029_planes06, w150D6Packet0029_planes07, w150D6Packet0029_planes08, w150D6Packet0029_planes09, w150D6Packet0029_planes10, w150D6Packet0029_planes11, w150D6Packet0029_planes12, w150D6Packet0029_planes13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs01 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs02 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs03 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs04 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs05 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs06 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs07 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs08 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs09 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs10 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs11 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs12 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs13 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 48 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_pairs_all : sliceLedger (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0029_pairs01, w150D6Packet0029_pairs02, w150D6Packet0029_pairs03, w150D6Packet0029_pairs04, w150D6Packet0029_pairs05, w150D6Packet0029_pairs06, w150D6Packet0029_pairs07, w150D6Packet0029_pairs08, w150D6Packet0029_pairs09, w150D6Packet0029_pairs10, w150D6Packet0029_pairs11, w150D6Packet0029_pairs12, w150D6Packet0029_pairs13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes01 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes02 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes03 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes04 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes05 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes06 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes07 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes08 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes09 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes10 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes11 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes12 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes13 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes14 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes15 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes16 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes17 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volumes_all : sliceLedger (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0029_volumes01, w150D6Packet0029_volumes02, w150D6Packet0029_volumes03, w150D6Packet0029_volumes04, w150D6Packet0029_volumes05, w150D6Packet0029_volumes06, w150D6Packet0029_volumes07, w150D6Packet0029_volumes08, w150D6Packet0029_volumes09, w150D6Packet0029_volumes10, w150D6Packet0029_volumes11, w150D6Packet0029_volumes12, w150D6Packet0029_volumes13, w150D6Packet0029_volumes14, w150D6Packet0029_volumes15, w150D6Packet0029_volumes16, w150D6Packet0029_volumes17] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0029 : List (ChamberPacket 5) := [w150D6Packet0029Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_checked : w150D6Packet0029.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0029_misc w150D6Packet0029_vertices_all_standard w150D6Packet0029_planes_all w150D6Packet0029_pairs_all w150D6Packet0029_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0029_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0029) 32651735040000000000000 68980896000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0030Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8928, 9000, 9072, 9678, 10266, 10656], 16⟩, [⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![570, 570, 570, 615, 615, 660], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![558, 558, 558, 633, 633, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 5, 8], ![0, 1, 2, 6, 5, 8], ![0, 1, 2, 6, 9, 8], ![0, 1, 6, 10, 5, 8], ![0, 1, 6, 10, 11, 8], ![0, 1, 6, 9, 11, 8], ![0, 1, 3, 12, 10, 5], ![0, 1, 3, 12, 4, 5], ![0, 1, 3, 6, 10, 5], ![0, 13, 14, 9, 11, 8], ![0, 13, 6, 10, 5, 8], ![0, 13, 6, 10, 11, 8], ![0, 13, 6, 9, 11, 8], ![0, 15, 13, 6, 10, 5], ![0, 15, 3, 12, 10, 5], ![0, 15, 3, 12, 4, 5], ![0, 15, 3, 6, 10, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2940⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 5⟩], ⟨0, 32940⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 5⟩], ⟨0, 19260⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 8160⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 5⟩], ⟨0, 19260⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 25⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 9⟩], ⟨0, 34464⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨9132, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨34464, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2940, 0⟩⟩, [9, 17], [10, 18]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 18⟩], ⟨0, 54420⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨11, 0⟩, ⟨7, 0⟩], ⟨41976, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨7, 0⟩], ⟨26352, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 21⟩, ⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 7⟩], ⟨0, 26352⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 8⟩, ⟨0, 22⟩, ⟨0, 11⟩, ⟨0, 7⟩], ⟨0, 26352⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2940⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [7, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [9, 10, 11, 11, 11, 5, 5, 5, 5, 6, 6, 6, 6], [10, 11, 11, 11, 5, 5, 5, 5, 6, 6, 6, 6], [11, 11, 11, 5, 5, 5, 5, 6, 6, 6, 6], [12, 13, 5, 5, 5, 5, 6, 6, 6, 6], [13, 5, 5, 5, 5, 6, 6, 6, 6], [5, 5, 5, 5, 6, 6, 6, 6], [14, 14, 14, 15, 15, 15, 15], [16, 17, 15, 15, 15, 15], [17, 15, 15, 15, 15], [15, 15, 15, 15], [18, 18, 18], [12, 19], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨28, by decide⟩],
    161390602950985728260060282036213558723664997311582708641894817345281748158309158435692708259955487190427254928191782912⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_misc : w150D6Packet0030Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_vertices01 : sliceAll w150D6Packet0030Packet.geometry.vertices (fastVertexTest w150D6Packet0030Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_vertices02 : sliceAll w150D6Packet0030Packet.geometry.vertices (fastVertexTest w150D6Packet0030Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_vertices03 : sliceAll w150D6Packet0030Packet.geometry.vertices (fastVertexTest w150D6Packet0030Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_vertices04 : sliceAll w150D6Packet0030Packet.geometry.vertices (fastVertexTest w150D6Packet0030Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_vertices_all : sliceLedger w150D6Packet0030Packet.geometry.vertices (fastVertexTest w150D6Packet0030Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0030_vertices01, w150D6Packet0030_vertices02, w150D6Packet0030_vertices03, w150D6Packet0030_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_vertices_all_standard : sliceLedger w150D6Packet0030Packet.geometry.vertices (w150D6Packet0030Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0030_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_planes01 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_planes02 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_planes03 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_planes04 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_planes05 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_planes06 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_planes07 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_planes_all : sliceLedger w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0030_planes01, w150D6Packet0030_planes02, w150D6Packet0030_planes03, w150D6Packet0030_planes04, w150D6Packet0030_planes05, w150D6Packet0030_planes06, w150D6Packet0030_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_pairs01 : sliceAll (List.range w150D6Packet0030Packet.geometry.faces.length) w150D6Packet0030Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_pairs02 : sliceAll (List.range w150D6Packet0030Packet.geometry.faces.length) w150D6Packet0030Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_pairs03 : sliceAll (List.range w150D6Packet0030Packet.geometry.faces.length) w150D6Packet0030Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_pairs04 : sliceAll (List.range w150D6Packet0030Packet.geometry.faces.length) w150D6Packet0030Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_pairs05 : sliceAll (List.range w150D6Packet0030Packet.geometry.faces.length) w150D6Packet0030Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_pairs_all : sliceLedger (List.range w150D6Packet0030Packet.geometry.faces.length) w150D6Packet0030Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0030_pairs01, w150D6Packet0030_pairs02, w150D6Packet0030_pairs03, w150D6Packet0030_pairs04, w150D6Packet0030_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_volumes01 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_volumes02 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_volumes03 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_volumes04 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_volumes05 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_volumes06 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_volumes07 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_volumes_all : sliceLedger (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0030_volumes01, w150D6Packet0030_volumes02, w150D6Packet0030_volumes03, w150D6Packet0030_volumes04, w150D6Packet0030_volumes05, w150D6Packet0030_volumes06, w150D6Packet0030_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0030 : List (ChamberPacket 5) := [w150D6Packet0030Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_checked : w150D6Packet0030.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0030_misc w150D6Packet0030_vertices_all_standard w150D6Packet0030_planes_all w150D6Packet0030_pairs_all w150D6Packet0030_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0030_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0030) 32651735040000000000000 12779078400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0031Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11106, 11382, 11688, 11901, 12579, 13344], 20⟩, [⟨![558, 558, 608, 608, 608, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![570, 570, 570, 615, 615, 660], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![558, 558, 576, 576, 660, 672], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![558, 558, 604, 604, 604, 672], 1⟩, ⟨![564, 564, 600, 600, 600, 672], 1⟩, ⟨![570, 570, 600, 600, 600, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 7, 8, 3], ![0, 1, 3, 4, 9, 10], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 11, 9, 10], ![0, 1, 3, 11, 12, 9], ![0, 1, 3, 6, 4, 9], ![0, 1, 3, 6, 12, 9], ![0, 1, 7, 13, 11, 12], ![0, 1, 7, 13, 14, 11], ![0, 1, 7, 3, 11, 12], ![0, 1, 7, 3, 6, 12], ![0, 1, 7, 8, 14, 11], ![0, 1, 7, 8, 3, 11], ![0, 15, 1, 2, 4, 5], ![0, 15, 1, 4, 9, 10], ![0, 15, 1, 4, 5, 10], ![0, 15, 16, 2, 4, 5], ![0, 17, 3, 4, 9, 10], ![0, 17, 3, 4, 5, 10], ![0, 17, 3, 11, 9, 10], ![0, 17, 3, 11, 12, 9], ![0, 17, 3, 6, 4, 9], ![0, 17, 3, 6, 12, 9], ![0, 17, 18, 3, 4, 5], ![0, 17, 18, 3, 6, 4], ![0, 17, 18, 16, 4, 5], ![0, 17, 15, 4, 9, 10], ![0, 17, 15, 4, 5, 10], ![0, 17, 15, 16, 4, 5], ![0, 19, 2, 3, 4, 5], ![0, 19, 2, 3, 6, 4], ![0, 19, 2, 7, 3, 6], ![0, 19, 2, 7, 8, 3], ![0, 19, 18, 3, 4, 5], ![0, 19, 18, 3, 6, 4], ![0, 19, 18, 16, 4, 5], ![0, 19, 16, 2, 4, 5]], [
      ⟨⟨![⟨5, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩], ⟨17640, 0⟩⟩, [0, 4, 5, 32], [1, 8, 9, 33]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨21, 0⟩, ⟨14, 0⟩, ⟨22, 0⟩, ⟨18, 0⟩], ⟨52920, 0⟩⟩, [0, 1, 32, 33], [2, 3, 34, 35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨29, 0⟩, ⟨21, 0⟩], ⟨45000, 0⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2940⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35], [16, 17, 18, 19, 39]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 19⟩, ⟨0, 13⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 48864⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 25⟩, ⟨0, 25⟩], ⟨0, 45000⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨17640, 0⟩⟩, [2, 34], [3, 35]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨0, 7⟩, ⟨0, 1⟩], ⟨2640, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨0, 2640⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩], ⟨48864, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩, ⟨17, 0⟩], ⟨48864, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [6, 7, 22, 23], [8, 9, 24, 25]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩], ⟨0, 3864⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨20, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨49980, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 25⟩, ⟨0, 26⟩, ⟨0, 42⟩, ⟨0, 34⟩], ⟨0, 83220⟩⟩, [10, 11, 14], [12, 13, 15]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨8, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨16740, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 163⟩, ⟨0, 156⟩, ⟨0, 252⟩, ⟨0, 204⟩], ⟨0, 499320⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨195, 0⟩, ⟨285, 0⟩, ⟨247, 0⟩, ⟨263, 0⟩, ⟨255, 0⟩], ⟨732960, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 39⟩, ⟨0, 32⟩], ⟨0, 65580⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 16⟩], ⟨0, 40044⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 19⟩], ⟨0, 27360⟩⟩, [16, 17, 18, 19], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [17, 29], [18, 30]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨35, 0⟩, ⟨49, 0⟩, ⟨0, 50⟩, ⟨1, 0⟩], ⟨46872, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 70⟩, ⟨0, 13⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨0, 93744⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨0, 78⟩, ⟨90, 0⟩, ⟨0, 12⟩], ⟨6696, 0⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨20088, 0⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 15⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 1116⟩⟩, [20, 21, 22, 23, 24, 25], [29, 30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨0, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 273⟩, ⟨0, 195⟩, ⟨0, 52⟩, ⟨60, 0⟩, ⟨0, 8⟩], ⟨0, 261144⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨8, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [26, 36], [27, 37]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨14, 0⟩, ⟨0, 16⟩, ⟨2, 0⟩], ⟨0, 0⟩⟩, [26, 27, 36, 37], [28, 38]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 16740⟩⟩, [26, 27, 28], [29, 30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [29, 30], [31]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 21⟩, ⟨0, 14⟩, ⟨0, 20⟩, ⟨0, 20⟩], ⟨0, 52920⟩⟩, [32, 33, 34, 35], [36, 37, 38]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩], ⟨44100, 0⟩⟩, [36, 37, 38], [39]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [7, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [8, 9, 9, 0, 0, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 0, 0, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [11, 12, 12, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [12, 12, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [13, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [14, 15, 15, 16, 16, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [15, 15, 16, 16, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [17, 18, 18, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [18, 18, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [15, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [19, 19, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22], [23, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22], [20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22], [24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29], [25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29], [30, 12, 12, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29], [12, 12, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29], [31, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29], [27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29], [32, 33, 34, 34, 34, 29, 29, 29, 29, 29, 29, 29, 29], [33, 34, 34, 34, 29, 29, 29, 29, 29, 29, 29, 29], [34, 34, 34, 29, 29, 29, 29, 29, 29, 29, 29], [23, 35, 29, 29, 29, 29, 29, 29, 29, 29], [35, 29, 29, 29, 29, 29, 29, 29, 29], [29, 29, 29, 29, 29, 29, 29, 29], [0, 1, 1, 36, 36, 36, 4], [1, 1, 36, 36, 36, 4], [7, 36, 36, 36, 4], [36, 36, 36, 4], [32, 33, 37], [33, 37], [37], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨28, by decide⟩],
    161390602950985728260060282036213558723664997311582708641894817345281748159067383772442746753010176126709821038900805632⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_misc : w150D6Packet0031Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_vertices01 : sliceAll w150D6Packet0031Packet.geometry.vertices (fastVertexTest w150D6Packet0031Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_vertices02 : sliceAll w150D6Packet0031Packet.geometry.vertices (fastVertexTest w150D6Packet0031Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_vertices03 : sliceAll w150D6Packet0031Packet.geometry.vertices (fastVertexTest w150D6Packet0031Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_vertices04 : sliceAll w150D6Packet0031Packet.geometry.vertices (fastVertexTest w150D6Packet0031Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_vertices05 : sliceAll w150D6Packet0031Packet.geometry.vertices (fastVertexTest w150D6Packet0031Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_vertices_all : sliceLedger w150D6Packet0031Packet.geometry.vertices (fastVertexTest w150D6Packet0031Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0031_vertices01, w150D6Packet0031_vertices02, w150D6Packet0031_vertices03, w150D6Packet0031_vertices04, w150D6Packet0031_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_vertices_all_standard : sliceLedger w150D6Packet0031Packet.geometry.vertices (w150D6Packet0031Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0031_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes01 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes02 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes03 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes04 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes05 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes06 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes07 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes08 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes09 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes10 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes11 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes12 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes13 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 36 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_planes_all : sliceLedger w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0031_planes01, w150D6Packet0031_planes02, w150D6Packet0031_planes03, w150D6Packet0031_planes04, w150D6Packet0031_planes05, w150D6Packet0031_planes06, w150D6Packet0031_planes07, w150D6Packet0031_planes08, w150D6Packet0031_planes09, w150D6Packet0031_planes10, w150D6Packet0031_planes11, w150D6Packet0031_planes12, w150D6Packet0031_planes13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_pairs01 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_pairs02 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_pairs03 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_pairs04 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_pairs05 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_pairs06 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_pairs07 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_pairs08 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_pairs09 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_pairs10 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_pairs_all : sliceLedger (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0031_pairs01, w150D6Packet0031_pairs02, w150D6Packet0031_pairs03, w150D6Packet0031_pairs04, w150D6Packet0031_pairs05, w150D6Packet0031_pairs06, w150D6Packet0031_pairs07, w150D6Packet0031_pairs08, w150D6Packet0031_pairs09, w150D6Packet0031_pairs10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes01 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes02 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes03 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes04 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes05 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes06 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes07 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes08 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes09 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes10 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes11 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes12 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes13 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes14 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volumes_all : sliceLedger (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0031_volumes01, w150D6Packet0031_volumes02, w150D6Packet0031_volumes03, w150D6Packet0031_volumes04, w150D6Packet0031_volumes05, w150D6Packet0031_volumes06, w150D6Packet0031_volumes07, w150D6Packet0031_volumes08, w150D6Packet0031_volumes09, w150D6Packet0031_volumes10, w150D6Packet0031_volumes11, w150D6Packet0031_volumes12, w150D6Packet0031_volumes13, w150D6Packet0031_volumes14] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0031 : List (ChamberPacket 5) := [w150D6Packet0031Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_checked : w150D6Packet0031.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0031_misc w150D6Packet0031_vertices_all_standard w150D6Packet0031_planes_all w150D6Packet0031_pairs_all w150D6Packet0031_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0031_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0031) 32651735040000000000000 88937222400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0032 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9675, 9819, 9891, 10002, 10449, 11364], 17⟩, [⟨![588, 588, 588, 588, 588, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![564, 564, 600, 600, 600, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![570, 570, 600, 600, 600, 660], 1⟩, ⟨![570, 570, 570, 615, 615, 660], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![567, 567, 567, 567, 660, 672], 1⟩, ⟨![2928, 2928, 2928, 2928, 2928, 3360], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 2, 7], ![0, 1, 8, 9, 10, 2], ![0, 11, 1, 3, 4, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 6, 3, 4], ![0, 12, 2, 6, 7, 4], ![0, 12, 11, 3, 4, 5]], [
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩], ⟨17640, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨20, 0⟩, ⟨22, 0⟩, ⟨18, 0⟩], ⟨52920, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2940⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 10584⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩], ⟨17640, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨21, 0⟩, ⟨14, 0⟩, ⟨22, 0⟩, ⟨18, 0⟩], ⟨52920, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨17640, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 7⟩], ⟨0, 18228⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨2, 0⟩], ⟨0, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨8, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 3, 3, 3, 3], [4, 1, 1, 1, 2, 3, 3, 3, 3], [1, 1, 1, 2, 3, 3, 3, 3], [5, 5, 2, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [7, 7, 7, 7], [8, 8, 9], [10, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558723664997311582708641894817345281748159067557997013961236396152521055259792183918592⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0032_fast : w150D6Packet0032.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0032_checked : w150D6Packet0032.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0032_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0032_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0032) 32651735040000000000000 58575208320 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0033 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6612, 8189, 8529, 8699, 8927, 9444], 14⟩, [⟨![456, 618, 618, 618, 618, 672], 1⟩, ⟨![456, 617, 617, 617, 617, 676], 1⟩, ⟨![1368, 1808, 1808, 1808, 1980, 2028], 3⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩, ⟨![456, 604, 604, 604, 660, 672], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨23, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨23, 0⟩], ⟨63636, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨45, 0⟩, ⟨43, 0⟩], ⟨127272, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 127272⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 42⟩, ⟨0, 44⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 127272⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨15, by decide⟩],
    161390602950985728260060282036213558722716428517437488827203644575111026925712714713622037598327172448953103011578642432⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0033_fast : w150D6Packet0033.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0033_checked : w150D6Packet0033.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0033_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0033_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0033) 32651735040000000000000 104430150400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0034Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9528, 11504, 12144, 12464, 12872, 13488], 20⟩, [⟨![456, 604, 604, 604, 660, 672], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![1368, 1808, 1808, 1808, 1980, 2028], 3⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 11, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 14, 6, 7, 5], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 10, 11, 4, 5]], [
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨36, 0⟩], ⟨112212, 0⟩⟩, [0, 8], [1, 2, 9, 10]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 38⟩, ⟨0, 38⟩, ⟨0, 41⟩, ⟨0, 36⟩], ⟨0, 112212⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 8, 9, 10, 11, 13, 14], [4, 5, 6, 7, 12, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨28548, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 12⟩], ⟨0, 37404⟩⟩, [1, 9, 13], [2, 10, 14]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 47484⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨15, 0⟩, ⟨14, 0⟩], ⟨42052, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 47484⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨15828, 0⟩⟩, [6, 15, 18], [7, 16, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨28548, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 9516⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 42⟩], ⟨0, 126156⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 42⟩, ⟨0, 44⟩, ⟨0, 43⟩, ⟨0, 42⟩], ⟨0, 126156⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 9, 9, 9, 9, 9, 9, 2, 2, 2], [4, 9, 9, 9, 9, 9, 9, 2, 2, 2], [9, 9, 9, 9, 9, 9, 2, 2, 2], [2, 10, 10, 11, 11, 12, 12, 12], [10, 10, 11, 11, 12, 12, 12], [4, 2, 2, 12, 12, 12], [2, 2, 12, 12, 12], [8, 12, 12, 12], [12, 12, 12], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722716428517437488827203644562851062598785603846755261381124698980003190034109825024⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_misc : w150D6Packet0034Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_vertices01 : sliceAll w150D6Packet0034Packet.geometry.vertices (fastVertexTest w150D6Packet0034Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_vertices02 : sliceAll w150D6Packet0034Packet.geometry.vertices (fastVertexTest w150D6Packet0034Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_vertices03 : sliceAll w150D6Packet0034Packet.geometry.vertices (fastVertexTest w150D6Packet0034Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_vertices04 : sliceAll w150D6Packet0034Packet.geometry.vertices (fastVertexTest w150D6Packet0034Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_vertices_all : sliceLedger w150D6Packet0034Packet.geometry.vertices (fastVertexTest w150D6Packet0034Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0034_vertices01, w150D6Packet0034_vertices02, w150D6Packet0034_vertices03, w150D6Packet0034_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_vertices_all_standard : sliceLedger w150D6Packet0034Packet.geometry.vertices (w150D6Packet0034Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0034_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_planes01 : sliceAll w150D6Packet0034Packet.geometry.planes (fun G => G.check w150D6Packet0034Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_planes02 : sliceAll w150D6Packet0034Packet.geometry.planes (fun G => G.check w150D6Packet0034Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_planes03 : sliceAll w150D6Packet0034Packet.geometry.planes (fun G => G.check w150D6Packet0034Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_planes04 : sliceAll w150D6Packet0034Packet.geometry.planes (fun G => G.check w150D6Packet0034Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_planes05 : sliceAll w150D6Packet0034Packet.geometry.planes (fun G => G.check w150D6Packet0034Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_planes_all : sliceLedger w150D6Packet0034Packet.geometry.planes (fun G => G.check w150D6Packet0034Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0034_planes01, w150D6Packet0034_planes02, w150D6Packet0034_planes03, w150D6Packet0034_planes04, w150D6Packet0034_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_pairs01 : sliceAll (List.range w150D6Packet0034Packet.geometry.faces.length) w150D6Packet0034Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_pairs02 : sliceAll (List.range w150D6Packet0034Packet.geometry.faces.length) w150D6Packet0034Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_pairs03 : sliceAll (List.range w150D6Packet0034Packet.geometry.faces.length) w150D6Packet0034Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_pairs04 : sliceAll (List.range w150D6Packet0034Packet.geometry.faces.length) w150D6Packet0034Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_pairs05 : sliceAll (List.range w150D6Packet0034Packet.geometry.faces.length) w150D6Packet0034Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_pairs_all : sliceLedger (List.range w150D6Packet0034Packet.geometry.faces.length) w150D6Packet0034Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0034_pairs01, w150D6Packet0034_pairs02, w150D6Packet0034_pairs03, w150D6Packet0034_pairs04, w150D6Packet0034_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_volumes01 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_volumes02 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_volumes03 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_volumes04 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_volumes05 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_volumes06 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_volumes07 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_volumes_all : sliceLedger (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0034_volumes01, w150D6Packet0034_volumes02, w150D6Packet0034_volumes03, w150D6Packet0034_volumes04, w150D6Packet0034_volumes05, w150D6Packet0034_volumes06, w150D6Packet0034_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0034 : List (ChamberPacket 5) := [w150D6Packet0034Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_checked : w150D6Packet0034.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0034_misc w150D6Packet0034_vertices_all_standard w150D6Packet0034_planes_all w150D6Packet0034_pairs_all w150D6Packet0034_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0034_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0034) 32651735040000000000000 81892736000 = true := by decide +kernel

end Goldbach.DS7.Finite

import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data032

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data068 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0276Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9374, 9686, 9842, 11182, 12636, 15680], 19⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 6, 9, 10], ![0, 1, 8, 6, 7, 10], ![0, 11, 1, 8, 9, 10], ![0, 12, 1, 3, 4, 5], ![0, 12, 13, 3, 4, 5], ![0, 12, 13, 14, 3, 5], ![0, 12, 13, 14, 15, 5], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 6, 7, 5], ![0, 16, 2, 6, 4, 5], ![0, 16, 13, 3, 4, 5], ![0, 16, 13, 14, 3, 5], ![0, 16, 13, 14, 15, 5], ![0, 16, 17, 2, 3, 5], ![0, 16, 17, 2, 7, 5], ![0, 16, 17, 14, 3, 5], ![0, 16, 17, 14, 15, 5], ![0, 16, 17, 18, 7, 5], ![0, 16, 17, 18, 15, 5]], [
      ⟨⟨![⟨0, 26⟩, ⟨0, 110⟩, ⟨0, 0⟩, ⟨0, 68⟩, ⟨0, 357⟩], ⟨0, 346800⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 21⟩, ⟨0, 5⟩, ⟨0, 357⟩], ⟨0, 276492⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 21⟩, ⟨17, 0⟩, ⟨0, 21⟩], ⟨3036, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩], ⟨20400, 0⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨21, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [0, 1, 2, 3, 4, 5], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨110, 0⟩, ⟨0, 63⟩, ⟨5, 0⟩, ⟨357, 0⟩], ⟨276492, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨0, 341⟩, ⟨0, 21⟩, ⟨0, 5⟩, ⟨0, 357⟩], ⟨0, 276492⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨0, 289⟩, ⟨651, 0⟩, ⟨5, 0⟩, ⟨357, 0⟩], ⟨276492, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩], ⟨18168, 0⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨73236, 0⟩⟩, [6], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨19, 0⟩, ⟨11, 0⟩, ⟨34, 0⟩], ⟨70008, 0⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨2928, 0⟩⟩, [7, 8, 9, 10], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [8, 14], [9, 10, 15, 16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [9, 15, 19], [10, 16, 20]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨0, 194⟩, ⟨0, 34⟩, ⟨0, 102⟩, ⟨0, 493⟩], ⟨0, 545088⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨29, 0⟩], ⟨32064, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨36618, 0⟩⟩, [11, 12, 13], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 5⟩], ⟨9624, 0⟩⟩, [14, 15, 16], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3474, 0⟩⟩, [17, 18, 21], [19, 20, 22]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨9, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨36618, 0⟩⟩, [17, 18], [21, 22]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 5⟩], ⟨9624, 0⟩⟩, [19, 20], [21, 22]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [17, 15, 15, 15, 16, 16, 16, 16, 16, 16], [15, 15, 15, 16, 16, 16, 16, 16, 16], [12, 12, 18, 18, 18, 18, 18, 18], [13, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18], [19, 20, 20, 21, 21], [20, 20, 21, 21], [13, 22, 22], [22, 22], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0447 w150MassD6Chunk0447_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0447 w150MassD6Chunk0447_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨13, by decide⟩],
    161390602950985728260060282036149901347744549230967751617622312529403089411431372575296630200882741868653544057658671104⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_misc : w150D6Packet0276Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_vertices01 : sliceAll w150D6Packet0276Packet.geometry.vertices (fastVertexTest w150D6Packet0276Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_vertices02 : sliceAll w150D6Packet0276Packet.geometry.vertices (fastVertexTest w150D6Packet0276Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_vertices03 : sliceAll w150D6Packet0276Packet.geometry.vertices (fastVertexTest w150D6Packet0276Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_vertices04 : sliceAll w150D6Packet0276Packet.geometry.vertices (fastVertexTest w150D6Packet0276Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_vertices05 : sliceAll w150D6Packet0276Packet.geometry.vertices (fastVertexTest w150D6Packet0276Packet witness150Geometry) 16 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_vertices_all : sliceLedger w150D6Packet0276Packet.geometry.vertices (fastVertexTest w150D6Packet0276Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0276_vertices01, w150D6Packet0276_vertices02, w150D6Packet0276_vertices03, w150D6Packet0276_vertices04, w150D6Packet0276_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_vertices_all_standard : sliceLedger w150D6Packet0276Packet.geometry.vertices (w150D6Packet0276Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0276_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_planes01 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_planes02 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_planes03 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_planes04 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_planes05 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_planes06 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_planes07 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_planes08 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 21 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_planes_all : sliceLedger w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0276_planes01, w150D6Packet0276_planes02, w150D6Packet0276_planes03, w150D6Packet0276_planes04, w150D6Packet0276_planes05, w150D6Packet0276_planes06, w150D6Packet0276_planes07, w150D6Packet0276_planes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_pairs01 : sliceAll (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_pairs02 : sliceAll (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_pairs03 : sliceAll (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_pairs04 : sliceAll (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_pairs05 : sliceAll (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_pairs06 : sliceAll (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 20 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_pairs_all : sliceLedger (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0276_pairs01, w150D6Packet0276_pairs02, w150D6Packet0276_pairs03, w150D6Packet0276_pairs04, w150D6Packet0276_pairs05, w150D6Packet0276_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_volumes01 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_volumes02 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_volumes03 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_volumes04 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_volumes05 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_volumes06 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_volumes07 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_volumes08 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_volumes_all : sliceLedger (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0276_volumes01, w150D6Packet0276_volumes02, w150D6Packet0276_volumes03, w150D6Packet0276_volumes04, w150D6Packet0276_volumes05, w150D6Packet0276_volumes06, w150D6Packet0276_volumes07, w150D6Packet0276_volumes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0276 : List (ChamberPacket 5) := [w150D6Packet0276Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_checked : w150D6Packet0276.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0276_misc w150D6Packet0276_vertices_all_standard w150D6Packet0276_planes_all w150D6Packet0276_pairs_all w150D6Packet0276_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0276_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0276) 32651735040000000000000 644314500000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0277Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10166, 10634, 10868, 11116, 13320, 15896], 20⟩, [⟨![1077, 1077, 1077, 1077, 1320, 1572], 2⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩, ⟨![513, 513, 558, 558, 672, 786], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![1071, 1071, 1071, 1071, 1344, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 4], ![0, 1, 8, 11, 6, 5], ![0, 1, 8, 11, 9, 5], ![0, 1, 11, 6, 7, 5], ![0, 1, 11, 12, 7, 5], ![0, 1, 11, 12, 9, 5], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 2, 7, 5], ![0, 13, 1, 9, 4, 5], ![0, 13, 1, 9, 10, 4], ![0, 13, 1, 12, 7, 5], ![0, 13, 1, 12, 9, 5], ![0, 13, 14, 9, 4, 5], ![0, 13, 14, 9, 10, 4], ![0, 13, 14, 15, 4, 5], ![0, 13, 16, 2, 4, 5], ![0, 13, 16, 2, 7, 5], ![0, 13, 16, 15, 4, 5], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 5], ![0, 17, 2, 6, 7, 5], ![0, 17, 16, 2, 4, 5], ![0, 17, 16, 2, 7, 5], ![0, 17, 16, 15, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 19⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0, 3, 12, 21, 24, 27], [1, 4, 13, 22, 25, 28]⟩,
      ⟨⟨![⟨299, 0⟩, ⟨415, 0⟩, ⟨357, 0⟩, ⟨493, 0⟩, ⟨0, 0⟩], ⟨842214, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨0, 194⟩, ⟨0, 136⟩, ⟨0, 0⟩, ⟨0, 493⟩], ⟨0, 545088⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨29, 0⟩, ⟨0, 29⟩], ⟨17478, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨73236, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩], ⟨32064, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [3, 4, 12, 13], [5, 6, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨0, 23⟩], ⟨0, 15180⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 68⟩], ⟨0, 44880⟩⟩, [5, 14], [6, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 21⟩, ⟨5, 0⟩, ⟨34, 0⟩], ⟨22440, 0⟩⟩, [5, 6, 14, 15], [7, 8, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 7260⟩⟩, [7, 10, 16], [8, 11, 17]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨0, 5⟩], ⟨33318, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1320⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨18, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨73236, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨6948, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19], [20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨13, 0⟩], ⟨4272, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3474⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨13, 0⟩], ⟨4272, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨26, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [21, 22, 27, 28], [23, 29]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 6, 6, 7, 7, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 10, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [10, 10, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [11, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [12, 12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 6, 6, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [6, 6, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [9, 10, 10, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [10, 10, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [11, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [17, 15, 18, 18, 18, 16, 16, 16, 16, 16, 16], [15, 18, 18, 18, 16, 16, 16, 16, 16, 16], [18, 18, 18, 16, 16, 16, 16, 16, 16], [0, 19, 16, 16, 16, 16, 16, 16], [19, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16], [0, 20, 21, 21, 21], [20, 21, 21, 21], [21, 21, 21], [0, 19], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨17, by decide⟩],
    161390602950985728260060282036149901347744549230967744877635645741743140744677600820388961791596636233510423781772886016⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_misc : w150D6Packet0277Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_vertices01 : sliceAll w150D6Packet0277Packet.geometry.vertices (fastVertexTest w150D6Packet0277Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_vertices02 : sliceAll w150D6Packet0277Packet.geometry.vertices (fastVertexTest w150D6Packet0277Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_vertices03 : sliceAll w150D6Packet0277Packet.geometry.vertices (fastVertexTest w150D6Packet0277Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_vertices04 : sliceAll w150D6Packet0277Packet.geometry.vertices (fastVertexTest w150D6Packet0277Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_vertices05 : sliceAll w150D6Packet0277Packet.geometry.vertices (fastVertexTest w150D6Packet0277Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_vertices_all : sliceLedger w150D6Packet0277Packet.geometry.vertices (fastVertexTest w150D6Packet0277Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0277_vertices01, w150D6Packet0277_vertices02, w150D6Packet0277_vertices03, w150D6Packet0277_vertices04, w150D6Packet0277_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_vertices_all_standard : sliceLedger w150D6Packet0277Packet.geometry.vertices (w150D6Packet0277Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0277_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_planes01 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_planes02 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_planes03 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_planes04 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_planes05 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_planes06 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_planes07 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_planes08 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_planes_all : sliceLedger w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0277_planes01, w150D6Packet0277_planes02, w150D6Packet0277_planes03, w150D6Packet0277_planes04, w150D6Packet0277_planes05, w150D6Packet0277_planes06, w150D6Packet0277_planes07, w150D6Packet0277_planes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_pairs01 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_pairs02 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_pairs03 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_pairs04 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_pairs05 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_pairs06 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_pairs07 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_pairs08 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_pairs_all : sliceLedger (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0277_pairs01, w150D6Packet0277_pairs02, w150D6Packet0277_pairs03, w150D6Packet0277_pairs04, w150D6Packet0277_pairs05, w150D6Packet0277_pairs06, w150D6Packet0277_pairs07, w150D6Packet0277_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_volumes01 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_volumes02 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_volumes03 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_volumes04 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_volumes05 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_volumes06 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_volumes07 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_volumes08 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_volumes09 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_volumes10 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_volumes_all : sliceLedger (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0277_volumes01, w150D6Packet0277_volumes02, w150D6Packet0277_volumes03, w150D6Packet0277_volumes04, w150D6Packet0277_volumes05, w150D6Packet0277_volumes06, w150D6Packet0277_volumes07, w150D6Packet0277_volumes08, w150D6Packet0277_volumes09, w150D6Packet0277_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0277 : List (ChamberPacket 5) := [w150D6Packet0277Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_checked : w150D6Packet0277.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0277_misc w150D6Packet0277_vertices_all_standard w150D6Packet0277_planes_all w150D6Packet0277_pairs_all w150D6Packet0277_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0277_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0277) 32651735040000000000000 160099383600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0278Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7473, 7827, 9042, 9582, 10656, 13020], 16⟩, [⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 564, 564, 672, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![456, 456, 615, 615, 672, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 8736⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2, 3, 8, 9, 10], [4, 5, 6, 7, 17, 18, 19]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨13, 0⟩, ⟨47, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 4368⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 2184⟩⟩, [2, 9, 11], [3, 10, 12]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨15, 0⟩, ⟨49, 0⟩, ⟨32, 0⟩], ⟨91872, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩], ⟨0, 2448⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨45936, 0⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩], ⟨22968, 0⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨2448, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 2448⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 9, 9, 9, 9, 9, 9, 1, 1, 1], [4, 9, 9, 9, 9, 9, 9, 1, 1, 1], [9, 9, 9, 9, 9, 9, 1, 1, 1], [4, 10, 10, 11, 11, 12, 12, 12], [10, 10, 11, 11, 12, 12, 12], [8, 13, 13, 12, 12, 12], [13, 13, 12, 12, 12], [10, 12, 12, 12], [12, 12, 12], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0451 w150MassD6Chunk0451_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0451 w150MassD6Chunk0451_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0451 w150MassD6Chunk0451_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0451 w150MassD6Chunk0451_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0451 w150MassD6Chunk0451_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0451 w150MassD6Chunk0451_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901347744549230967751617712301059881592866861548227896520823238008841959940603640807424⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_misc : w150D6Packet0278Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_vertices01 : sliceAll w150D6Packet0278Packet.geometry.vertices (fastVertexTest w150D6Packet0278Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_vertices02 : sliceAll w150D6Packet0278Packet.geometry.vertices (fastVertexTest w150D6Packet0278Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_vertices03 : sliceAll w150D6Packet0278Packet.geometry.vertices (fastVertexTest w150D6Packet0278Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_vertices04 : sliceAll w150D6Packet0278Packet.geometry.vertices (fastVertexTest w150D6Packet0278Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_vertices_all : sliceLedger w150D6Packet0278Packet.geometry.vertices (fastVertexTest w150D6Packet0278Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0278_vertices01, w150D6Packet0278_vertices02, w150D6Packet0278_vertices03, w150D6Packet0278_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_vertices_all_standard : sliceLedger w150D6Packet0278Packet.geometry.vertices (w150D6Packet0278Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0278_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_planes01 : sliceAll w150D6Packet0278Packet.geometry.planes (fun G => G.check w150D6Packet0278Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_planes02 : sliceAll w150D6Packet0278Packet.geometry.planes (fun G => G.check w150D6Packet0278Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_planes03 : sliceAll w150D6Packet0278Packet.geometry.planes (fun G => G.check w150D6Packet0278Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_planes04 : sliceAll w150D6Packet0278Packet.geometry.planes (fun G => G.check w150D6Packet0278Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_planes05 : sliceAll w150D6Packet0278Packet.geometry.planes (fun G => G.check w150D6Packet0278Packet.geometry) 12 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_planes_all : sliceLedger w150D6Packet0278Packet.geometry.planes (fun G => G.check w150D6Packet0278Packet.geometry) 0 [3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0278_planes01, w150D6Packet0278_planes02, w150D6Packet0278_planes03, w150D6Packet0278_planes04, w150D6Packet0278_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_pairs01 : sliceAll (List.range w150D6Packet0278Packet.geometry.faces.length) w150D6Packet0278Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_pairs02 : sliceAll (List.range w150D6Packet0278Packet.geometry.faces.length) w150D6Packet0278Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_pairs03 : sliceAll (List.range w150D6Packet0278Packet.geometry.faces.length) w150D6Packet0278Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_pairs04 : sliceAll (List.range w150D6Packet0278Packet.geometry.faces.length) w150D6Packet0278Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_pairs05 : sliceAll (List.range w150D6Packet0278Packet.geometry.faces.length) w150D6Packet0278Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_pairs_all : sliceLedger (List.range w150D6Packet0278Packet.geometry.faces.length) w150D6Packet0278Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0278_pairs01, w150D6Packet0278_pairs02, w150D6Packet0278_pairs03, w150D6Packet0278_pairs04, w150D6Packet0278_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_volumes01 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_volumes02 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_volumes03 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_volumes04 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_volumes05 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_volumes06 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_volumes07 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_volumes_all : sliceLedger (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0278_volumes01, w150D6Packet0278_volumes02, w150D6Packet0278_volumes03, w150D6Packet0278_volumes04, w150D6Packet0278_volumes05, w150D6Packet0278_volumes06, w150D6Packet0278_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0278 : List (ChamberPacket 5) := [w150D6Packet0278Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_checked : w150D6Packet0278.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0278_misc w150D6Packet0278_vertices_all_standard w150D6Packet0278_planes_all w150D6Packet0278_pairs_all w150D6Packet0278_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0278_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0278) 32651735040000000000000 1684450144800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0279Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9327, 9741, 10680, 11808, 13296, 17148], 20⟩, [⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 564, 564, 672, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 13, 14, 15, 16], ![0, 9, 13, 14, 16, 17], ![0, 9, 13, 18, 14, 15], ![0, 9, 10, 15, 11, 12], ![0, 9, 10, 15, 16, 12], ![0, 9, 10, 14, 15, 16], ![0, 9, 10, 14, 16, 17], ![0, 19, 6, 3, 4, 5], ![0, 19, 6, 7, 4, 5], ![0, 19, 6, 7, 8, 5], ![0, 19, 10, 11, 4, 5], ![0, 19, 10, 11, 12, 5], ![0, 19, 10, 3, 4, 5], ![0, 19, 15, 11, 4, 5], ![0, 19, 15, 11, 12, 5], ![0, 19, 15, 7, 4, 5], ![0, 19, 15, 7, 8, 5], ![0, 19, 15, 16, 12, 5], ![0, 19, 15, 16, 8, 5], ![0, 19, 10, 15, 11, 12], ![0, 19, 10, 15, 16, 12], ![0, 19, 10, 14, 15, 16], ![0, 19, 10, 14, 16, 17]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 8736⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1128⟩⟩, [0, 1, 2, 3, 15, 16, 17], [4, 5, 6, 7, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 3, 15, 16, 17], [8, 9, 10, 11, 12, 13, 14, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 8⟩], ⟨0, 12828⟩⟩, [0, 1, 2, 3], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 4368⟩⟩, [1, 15], [2, 3, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 2184⟩⟩, [2, 16, 23], [3, 17, 24]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 16⟩], ⟨0, 26784⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1788⟩⟩, [4, 5, 6, 7, 18, 19, 20], [8, 9, 10, 11, 12, 13, 14, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 8⟩], ⟨0, 3804⟩⟩, [4, 5, 6, 7], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 6696⟩⟩, [5, 18], [6, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩], ⟨13392, 0⟩⟩, [5, 6, 18, 19], [7, 20]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨32220, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨10500, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30396⟩⟩, [11, 27], [12, 28]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32220⟩⟩, [11, 12, 27, 28], [13, 14, 29, 30]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32220⟩⟩, [13, 29], [14, 30]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 16⟩], ⟨0, 25656⟩⟩, [15, 16, 17], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 7608⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 16⟩], ⟨10440, 0⟩⟩, [21, 22, 25], [23, 24, 26]⟩,
      ⟨⟨![⟨66, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 272⟩], ⟨0, 129336⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21000⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29, 30]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨0, 30⟩, ⟨0, 255⟩, ⟨0, 255⟩, ⟨0, 272⟩], ⟨0, 436152⟩⟩, [23, 24], [25, 26]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 12, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 16, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [16, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [17, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [4, 4, 1, 1, 1, 18, 18, 18, 18, 18, 18, 2, 2, 2, 2], [5, 1, 1, 1, 18, 18, 18, 18, 18, 18, 2, 2, 2, 2], [1, 1, 1, 18, 18, 18, 18, 18, 18, 2, 2, 2, 2], [9, 10, 19, 19, 19, 19, 19, 19, 7, 7, 7, 7], [10, 19, 19, 19, 19, 19, 19, 7, 7, 7, 7], [19, 19, 19, 19, 19, 19, 7, 7, 7, 7], [20, 21, 21, 22, 22, 23, 23, 23, 23], [21, 21, 22, 22, 23, 23, 23, 23], [5, 24, 24, 23, 23, 23, 23], [24, 24, 23, 23, 23, 23], [21, 23, 23, 23, 23], [23, 23, 23, 23], [15, 16, 16], [16, 16], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0454 w150MassD6Chunk0454_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0455 w150MassD6Chunk0455_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0456 w150MassD6Chunk0456_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901347744549230967751617712301059881592866861722452467735306623985236305379356923920384⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_misc : w150D6Packet0279Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_vertices01 : sliceAll w150D6Packet0279Packet.geometry.vertices (fastVertexTest w150D6Packet0279Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_vertices02 : sliceAll w150D6Packet0279Packet.geometry.vertices (fastVertexTest w150D6Packet0279Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_vertices03 : sliceAll w150D6Packet0279Packet.geometry.vertices (fastVertexTest w150D6Packet0279Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_vertices04 : sliceAll w150D6Packet0279Packet.geometry.vertices (fastVertexTest w150D6Packet0279Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_vertices05 : sliceAll w150D6Packet0279Packet.geometry.vertices (fastVertexTest w150D6Packet0279Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_vertices_all : sliceLedger w150D6Packet0279Packet.geometry.vertices (fastVertexTest w150D6Packet0279Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0279_vertices01, w150D6Packet0279_vertices02, w150D6Packet0279_vertices03, w150D6Packet0279_vertices04, w150D6Packet0279_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_vertices_all_standard : sliceLedger w150D6Packet0279Packet.geometry.vertices (w150D6Packet0279Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0279_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_planes01 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_planes02 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_planes03 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_planes04 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_planes05 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_planes06 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_planes07 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_planes08 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_planes09 : sliceAll w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_planes_all : sliceLedger w150D6Packet0279Packet.geometry.planes (fun G => G.check w150D6Packet0279Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0279_planes01, w150D6Packet0279_planes02, w150D6Packet0279_planes03, w150D6Packet0279_planes04, w150D6Packet0279_planes05, w150D6Packet0279_planes06, w150D6Packet0279_planes07, w150D6Packet0279_planes08, w150D6Packet0279_planes09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_pairs01 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_pairs02 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_pairs03 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_pairs04 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_pairs05 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_pairs06 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_pairs07 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_pairs08 : sliceAll (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 28 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_pairs_all : sliceLedger (List.range w150D6Packet0279Packet.geometry.faces.length) w150D6Packet0279Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0279_pairs01, w150D6Packet0279_pairs02, w150D6Packet0279_pairs03, w150D6Packet0279_pairs04, w150D6Packet0279_pairs05, w150D6Packet0279_pairs06, w150D6Packet0279_pairs07, w150D6Packet0279_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volumes01 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volumes02 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volumes03 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volumes04 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volumes05 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volumes06 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volumes07 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volumes08 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volumes09 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volumes10 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volumes11 : sliceAll (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volumes_all : sliceLedger (List.finRange w150D6Packet0279Packet.masses.length) (w150D6Packet0279Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0279_volumes01, w150D6Packet0279_volumes02, w150D6Packet0279_volumes03, w150D6Packet0279_volumes04, w150D6Packet0279_volumes05, w150D6Packet0279_volumes06, w150D6Packet0279_volumes07, w150D6Packet0279_volumes08, w150D6Packet0279_volumes09, w150D6Packet0279_volumes10, w150D6Packet0279_volumes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0279 : List (ChamberPacket 5) := [w150D6Packet0279Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_checked : w150D6Packet0279.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0279_misc w150D6Packet0279_vertices_all_standard w150D6Packet0279_planes_all w150D6Packet0279_pairs_all w150D6Packet0279_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0279_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0279) 32651735040000000000000 896383065600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0280Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8625, 9111, 9954, 10734, 11988, 14388], 18⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 9, 6, 5], ![0, 1, 10, 9, 8, 5], ![0, 1, 10, 11, 6, 5], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 3, 6, 5], ![0, 1, 12, 11, 6, 5], ![0, 13, 12, 3, 4, 5], ![0, 13, 12, 3, 6, 5], ![0, 13, 12, 11, 6, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 15, 4, 5], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 5], ![0, 16, 2, 7, 4, 5], ![0, 16, 2, 7, 8, 5], ![0, 16, 2, 9, 6, 5], ![0, 16, 2, 9, 8, 5], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 5], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 7, 4, 5], ![0, 16, 17, 7, 8, 5], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 8⟩], ⟨0, 21396⟩⟩, [0, 9, 12, 15, 18, 24], [1, 10, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩], ⟨3840, 0⟩⟩, [0, 1, 18, 19], [2, 3, 20, 21]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [0, 1, 2, 18, 19, 20, 27], [3, 4, 5, 21, 22, 23, 28]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 13⟩], ⟨0, 64272⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨7, 0⟩], ⟨0, 3840⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 13⟩], ⟨0, 64272⟩⟩, [2, 3, 20, 21], [4, 5, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3756⟩⟩, [4, 6, 22], [5, 7, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨8, 0⟩], ⟨7512, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨19, 0⟩], ⟨21312, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 16⟩], ⟨0, 42792⟩⟩, [9, 10, 12, 13], [11, 14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨65148, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨65148, 0⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4716, 0⟩⟩, [18, 19, 20, 21, 22, 23, 27, 28], [24, 25, 26, 29]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 9, 10, 10, 10, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 10, 10, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 10, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 1, 1, 2, 2, 15, 15, 15, 16, 16, 16], [1, 1, 2, 2, 15, 15, 15, 16, 16, 16], [2, 7, 7, 15, 15, 15, 16, 16, 16], [7, 7, 15, 15, 15, 16, 16, 16], [8, 15, 15, 15, 16, 16, 16], [15, 15, 15, 16, 16, 16], [0, 14, 17, 17, 17], [14, 17, 17, 17], [17, 17, 17], [2, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347744549230967751617609457025049017489226862653986686416676587850357842961693147136⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_misc : w150D6Packet0280Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_vertices01 : sliceAll w150D6Packet0280Packet.geometry.vertices (fastVertexTest w150D6Packet0280Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_vertices02 : sliceAll w150D6Packet0280Packet.geometry.vertices (fastVertexTest w150D6Packet0280Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_vertices03 : sliceAll w150D6Packet0280Packet.geometry.vertices (fastVertexTest w150D6Packet0280Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_vertices04 : sliceAll w150D6Packet0280Packet.geometry.vertices (fastVertexTest w150D6Packet0280Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_vertices05 : sliceAll w150D6Packet0280Packet.geometry.vertices (fastVertexTest w150D6Packet0280Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_vertices_all : sliceLedger w150D6Packet0280Packet.geometry.vertices (fastVertexTest w150D6Packet0280Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0280_vertices01, w150D6Packet0280_vertices02, w150D6Packet0280_vertices03, w150D6Packet0280_vertices04, w150D6Packet0280_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_vertices_all_standard : sliceLedger w150D6Packet0280Packet.geometry.vertices (w150D6Packet0280Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0280_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_planes01 : sliceAll w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_planes02 : sliceAll w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_planes03 : sliceAll w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_planes04 : sliceAll w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_planes05 : sliceAll w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_planes06 : sliceAll w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_planes_all : sliceLedger w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0280_planes01, w150D6Packet0280_planes02, w150D6Packet0280_planes03, w150D6Packet0280_planes04, w150D6Packet0280_planes05, w150D6Packet0280_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_pairs01 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_pairs02 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_pairs03 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_pairs04 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_pairs05 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_pairs06 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_pairs07 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_pairs08 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_pairs_all : sliceLedger (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0280_pairs01, w150D6Packet0280_pairs02, w150D6Packet0280_pairs03, w150D6Packet0280_pairs04, w150D6Packet0280_pairs05, w150D6Packet0280_pairs06, w150D6Packet0280_pairs07, w150D6Packet0280_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_volumes01 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_volumes02 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_volumes03 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_volumes04 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_volumes05 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_volumes06 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_volumes07 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_volumes08 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_volumes09 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_volumes10 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_volumes_all : sliceLedger (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0280_volumes01, w150D6Packet0280_volumes02, w150D6Packet0280_volumes03, w150D6Packet0280_volumes04, w150D6Packet0280_volumes05, w150D6Packet0280_volumes06, w150D6Packet0280_volumes07, w150D6Packet0280_volumes08, w150D6Packet0280_volumes09, w150D6Packet0280_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0280 : List (ChamberPacket 5) := [w150D6Packet0280Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_checked : w150D6Packet0280.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0280_misc w150D6Packet0280_vertices_all_standard w150D6Packet0280_planes_all w150D6Packet0280_pairs_all w150D6Packet0280_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0280_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0280) 32651735040000000000000 715833093600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0281Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13071, 13701, 14244, 16116, 17964, 22104], 27⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 9, 6, 5], ![0, 1, 10, 9, 8, 5], ![0, 1, 10, 11, 8, 5], ![0, 1, 10, 2, 3, 6], ![0, 1, 10, 2, 9, 6], ![0, 1, 10, 12, 2, 3], ![0, 1, 10, 12, 3, 13], ![0, 1, 14, 7, 4, 5], ![0, 1, 14, 7, 8, 5], ![0, 1, 14, 11, 8, 5], ![0, 15, 14, 7, 4, 5], ![0, 15, 14, 7, 8, 5], ![0, 15, 14, 11, 8, 5], ![0, 15, 16, 11, 8, 5], ![0, 15, 16, 17, 8, 5], ![0, 15, 16, 17, 18, 5], ![0, 15, 19, 7, 4, 5], ![0, 15, 19, 7, 8, 5], ![0, 15, 19, 20, 4, 5], ![0, 15, 19, 20, 18, 5], ![0, 15, 19, 17, 8, 5], ![0, 15, 19, 17, 18, 5], ![0, 21, 1, 10, 12, 13], ![0, 22, 10, 9, 6, 5], ![0, 22, 10, 9, 8, 5], ![0, 22, 10, 11, 8, 5], ![0, 22, 16, 11, 8, 5], ![0, 22, 16, 17, 8, 5], ![0, 22, 16, 17, 18, 5], ![0, 22, 23, 9, 6, 5], ![0, 22, 23, 9, 8, 5], ![0, 22, 23, 17, 8, 5], ![0, 22, 23, 17, 18, 5], ![0, 22, 23, 24, 6, 5], ![0, 22, 23, 24, 18, 5], ![0, 25, 2, 3, 4, 5], ![0, 25, 2, 3, 6, 5], ![0, 25, 2, 7, 4, 5], ![0, 25, 2, 7, 8, 5], ![0, 25, 2, 9, 6, 5], ![0, 25, 2, 9, 8, 5], ![0, 25, 26, 3, 4, 5], ![0, 25, 26, 3, 6, 5], ![0, 25, 26, 20, 4, 5], ![0, 25, 26, 20, 18, 5], ![0, 25, 26, 24, 6, 5], ![0, 25, 26, 24, 18, 5], ![0, 25, 19, 7, 4, 5], ![0, 25, 19, 7, 8, 5], ![0, 25, 19, 20, 4, 5], ![0, 25, 19, 20, 18, 5], ![0, 25, 19, 17, 8, 5], ![0, 25, 19, 17, 18, 5], ![0, 25, 23, 9, 6, 5], ![0, 25, 23, 9, 8, 5], ![0, 25, 23, 17, 8, 5], ![0, 25, 23, 17, 18, 5], ![0, 25, 23, 24, 6, 5], ![0, 25, 23, 24, 18, 5]], [
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 357⟩, ⟨0, 341⟩, ⟨336, 0⟩], ⟨0, 194088⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨130, 0⟩, ⟨1026, 0⟩, ⟨1785, 0⟩, ⟨2601, 0⟩, ⟨1904, 0⟩], ⟨4335816, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨1318, 0⟩, ⟨0, 357⟩, ⟨1003, 0⟩, ⟨5712, 0⟩], ⟨4853976, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨38, 0⟩, ⟨0, 21⟩, ⟨59, 0⟩, ⟨336, 0⟩], ⟨285528, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 357⟩, ⟨0, 341⟩, ⟨0, 0⟩], ⟨0, 415848⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨105, 0⟩, ⟨153, 0⟩, ⟨112, 0⟩], ⟨255048, 0⟩⟩, [0, 1, 2, 3, 4, 5], [13, 14, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨21, 0⟩, ⟨29, 0⟩, ⟨21, 0⟩], ⟨50376, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 21⟩, ⟨17, 0⟩, ⟨0, 21⟩], ⟨3036, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [28]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩], ⟨20400, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨21, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨3756, 0⟩⟩, [2, 13, 16, 22, 43, 53], [3, 14, 17, 23, 44, 54]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨110, 0⟩, ⟨357, 0⟩, ⟨425, 0⟩, ⟨0, 0⟩], ⟨509592, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨37, 0⟩, ⟨84, 0⟩, ⟨121, 0⟩, ⟨84, 0⟩], ⟨198780, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨53, 0⟩, ⟨168, 0⟩, ⟨242, 0⟩, ⟨168, 0⟩], ⟨397560, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 25⟩, ⟨0, 21⟩], ⟨0, 43836⟩⟩, [6, 7, 8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩], ⟨29976, 0⟩⟩, [6, 7, 8], [13, 14, 15]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨110, 0⟩, ⟨357, 0⟩, ⟨425, 0⟩, ⟨357, 0⟩], ⟨745212, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 357⟩, ⟨0, 341⟩, ⟨0, 357⟩], ⟨0, 651468⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨42, 0⟩, ⟨50, 0⟩, ⟨21, 0⟩], ⟨73812, 0⟩⟩, [9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨0, 341⟩, ⟨0, 357⟩, ⟨0, 341⟩, ⟨0, 357⟩], ⟨0, 651468⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨8, 0⟩], ⟨7512, 0⟩⟩, [13, 14, 16, 17], [15, 18]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨19, 0⟩], ⟨21312, 0⟩⟩, [16, 17, 18], [19, 20, 21]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨30, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩], ⟨64272, 0⟩⟩, [16, 17, 18], [22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 45000⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 41, 43, 44, 47, 49, 50, 53, 54, 55, 56, 57, 58], [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 46, 48, 51, 52, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨14, 0⟩, ⟨16, 0⟩], ⟨42792, 0⟩⟩, [19, 32], [20, 21, 33, 34]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩], ⟨3840, 0⟩⟩, [19, 20, 21], [22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨7, 0⟩, ⟨8, 0⟩, ⟨7, 0⟩, ⟨8, 0⟩], ⟨21396, 0⟩⟩, [20, 26, 33, 37, 57, 61], [21, 27, 34, 38, 58, 62]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨22, 0⟩, ⟨30, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩], ⟨64272, 0⟩⟩, [22, 23, 53, 54], [24, 25, 55, 56]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [22, 23, 24, 49, 53, 54, 55], [25, 26, 27, 50, 56, 57, 58]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨7, 0⟩], ⟨0, 3840⟩⟩, [24, 25, 55, 56], [26, 27, 57, 58]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩], ⟨18168, 0⟩⟩, [28], [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨73236, 0⟩⟩, [28], [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨5580, 0⟩⟩, [29, 35, 45, 59], [30, 36, 46, 60]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩], ⟨11160, 0⟩⟩, [29, 30], [31]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨23, 0⟩, ⟨2, 0⟩], ⟨29064, 0⟩⟩, [29, 30, 31], [32, 33, 34]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨19, 0⟩, ⟨11, 0⟩, ⟨34, 0⟩], ⟨70008, 0⟩⟩, [29, 30, 31], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨2928, 0⟩⟩, [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨6, 0⟩], ⟨0, 2088⟩⟩, [32, 33, 34], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6744, 0⟩⟩, [35, 36, 39, 41, 42, 43, 44, 45, 46, 47, 48, 51, 59, 60, 63], [37, 38, 40, 49, 50, 52, 53, 54, 55, 56, 57, 58, 61, 62, 64]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨26, 0⟩, ⟨19, 0⟩, ⟨11, 0⟩, ⟨34, 0⟩], ⟨70008, 0⟩⟩, [35, 36, 59, 60], [39, 40, 63, 64]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨6, 0⟩], ⟨0, 2088⟩⟩, [37, 38, 61, 62], [39, 40, 63, 64]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨15, 0⟩, ⟨23, 0⟩, ⟨17, 0⟩], ⟨36888, 0⟩⟩, [41, 42], [43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨17, 0⟩], ⟨14568, 0⟩⟩, [41, 42], [45, 46]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨18, 0⟩, ⟨21, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [41, 42, 43, 44, 45, 46], [47, 48, 49, 50, 51, 52]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨5832, 0⟩⟩, [41, 42, 43, 44, 45, 46, 47, 48], [51, 52, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨0, 3576⟩⟩, [47, 48, 49, 50, 51, 52], [53, 54, 55, 56, 57, 58]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨0, 2928⟩⟩, [47, 48, 49, 50, 51, 52], [59, 60, 61, 62, 63, 64]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 0, 0, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [0, 0, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 13, 14, 14, 14, 14, 15, 15, 15, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 14, 14, 14, 14, 15, 15, 15, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 14, 14, 14, 15, 15, 15, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 17, 17, 18, 18, 18, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [17, 17, 18, 18, 18, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [19, 18, 18, 18, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [18, 18, 18, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 20, 21, 21, 21, 22, 22, 22, 22, 22, 22, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25], [20, 21, 21, 21, 22, 22, 22, 22, 22, 22, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25], [21, 21, 21, 22, 22, 22, 22, 22, 22, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25], [26, 26, 27, 27, 27, 27, 27, 27, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25], [28, 27, 27, 27, 27, 27, 27, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25], [27, 27, 27, 27, 27, 27, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25], [10, 29, 29, 30, 30, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25], [29, 29, 30, 30, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25], [30, 31, 31, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25], [31, 31, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25], [28, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25], [23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25], [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [34, 35, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38], [35, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38], [36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38], [26, 26, 39, 39, 39, 39, 39, 39, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38], [28, 39, 39, 39, 39, 39, 39, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38], [39, 39, 39, 39, 39, 39, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38], [34, 40, 40, 41, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38], [40, 40, 41, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38], [28, 42, 42, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38], [42, 42, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38], [40, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38], [38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38], [24, 43, 43, 44, 44, 45, 45, 45, 45, 45, 45, 40, 40, 40, 40, 40, 40, 46, 46, 46, 46, 46, 46], [43, 43, 44, 44, 45, 45, 45, 45, 45, 45, 40, 40, 40, 40, 40, 40, 46, 46, 46, 46, 46, 46], [10, 24, 24, 45, 45, 45, 45, 45, 45, 40, 40, 40, 40, 40, 40, 46, 46, 46, 46, 46, 46], [24, 24, 45, 45, 45, 45, 45, 45, 40, 40, 40, 40, 40, 40, 46, 46, 46, 46, 46, 46], [34, 45, 45, 45, 45, 45, 45, 40, 40, 40, 40, 40, 40, 46, 46, 46, 46, 46, 46], [45, 45, 45, 45, 45, 45, 40, 40, 40, 40, 40, 40, 46, 46, 46, 46, 46, 46], [24, 40, 40, 46, 46, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48], [40, 40, 46, 46, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48], [30, 24, 24, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48], [24, 24, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48], [40, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48], [47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48], [10, 29, 29, 30, 30, 24, 24, 24, 24, 24, 24], [29, 29, 30, 30, 24, 24, 24, 24, 24, 24], [30, 31, 31, 24, 24, 24, 24, 24, 24], [31, 31, 24, 24, 24, 24, 24, 24], [28, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24], [34, 40, 40, 41, 41], [40, 40, 41, 41], [28, 42, 42], [42, 42], [40], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0461 w150MassD6Chunk0461_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0461 w150MassD6Chunk0461_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0461 w150MassD6Chunk0461_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0461 w150MassD6Chunk0461_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0461 w150MassD6Chunk0461_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0462 w150MassD6Chunk0462_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0462 w150MassD6Chunk0462_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0462 w150MassD6Chunk0462_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0462 w150MassD6Chunk0462_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0462 w150MassD6Chunk0462_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0463 w150MassD6Chunk0463_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0464 w150MassD6Chunk0464_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨23, by decide⟩],
    161390602950985728260060282036149901347744549230967751617609457025049017489227036878557900900062564244703281714976260096⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0282Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7731, 8385, 9072, 9144, 10656, 12612], 16⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![507, 507, 564, 564, 672, 786], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 4], ![0, 1, 8, 11, 7, 5], ![0, 1, 8, 11, 9, 5], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 9, 4, 5], ![0, 1, 12, 9, 10, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 12, 3, 4, 5], ![0, 15, 12, 9, 4, 5], ![0, 15, 12, 9, 10, 4]], [
      ⟨⟨![⟨0, 32⟩, ⟨0, 28⟩, ⟨0, 45⟩, ⟨0, 15⟩, ⟨0, 32⟩], ⟨0, 85584⟩⟩, [0, 13], [1, 2, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [0, 1, 2, 9, 17], [3, 4, 5, 6, 7, 8, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 8736⟩⟩, [0, 1, 2, 12, 13, 14, 15], [9, 10, 11, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨23400, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [1, 3, 14], [2, 4, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 15024⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨22, 0⟩, ⟨39, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨64272, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 30048⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨20148, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [10, 18], [11, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 32⟩], ⟨0, 38424⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [10, 10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [11, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 13, 2, 2, 2, 2], [0, 0, 2, 2, 2, 2], [5, 2, 2, 2, 2], [2, 2, 2, 2], [14, 14, 14], [1, 1], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨12, by decide⟩],
    161390602950985728260060282036149901347744549230967744877622790237389068822473090899079018007390482215214722685807362048⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_misc : w150D6Packet0282Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_vertices01 : sliceAll w150D6Packet0282Packet.geometry.vertices (fastVertexTest w150D6Packet0282Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_vertices02 : sliceAll w150D6Packet0282Packet.geometry.vertices (fastVertexTest w150D6Packet0282Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_vertices03 : sliceAll w150D6Packet0282Packet.geometry.vertices (fastVertexTest w150D6Packet0282Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_vertices04 : sliceAll w150D6Packet0282Packet.geometry.vertices (fastVertexTest w150D6Packet0282Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_vertices_all : sliceLedger w150D6Packet0282Packet.geometry.vertices (fastVertexTest w150D6Packet0282Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0282_vertices01, w150D6Packet0282_vertices02, w150D6Packet0282_vertices03, w150D6Packet0282_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_vertices_all_standard : sliceLedger w150D6Packet0282Packet.geometry.vertices (w150D6Packet0282Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0282_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_planes01 : sliceAll w150D6Packet0282Packet.geometry.planes (fun G => G.check w150D6Packet0282Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_planes02 : sliceAll w150D6Packet0282Packet.geometry.planes (fun G => G.check w150D6Packet0282Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_planes03 : sliceAll w150D6Packet0282Packet.geometry.planes (fun G => G.check w150D6Packet0282Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_planes04 : sliceAll w150D6Packet0282Packet.geometry.planes (fun G => G.check w150D6Packet0282Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_planes05 : sliceAll w150D6Packet0282Packet.geometry.planes (fun G => G.check w150D6Packet0282Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_planes_all : sliceLedger w150D6Packet0282Packet.geometry.planes (fun G => G.check w150D6Packet0282Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0282_planes01, w150D6Packet0282_planes02, w150D6Packet0282_planes03, w150D6Packet0282_planes04, w150D6Packet0282_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_pairs01 : sliceAll (List.range w150D6Packet0282Packet.geometry.faces.length) w150D6Packet0282Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_pairs02 : sliceAll (List.range w150D6Packet0282Packet.geometry.faces.length) w150D6Packet0282Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_pairs03 : sliceAll (List.range w150D6Packet0282Packet.geometry.faces.length) w150D6Packet0282Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_pairs04 : sliceAll (List.range w150D6Packet0282Packet.geometry.faces.length) w150D6Packet0282Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_pairs05 : sliceAll (List.range w150D6Packet0282Packet.geometry.faces.length) w150D6Packet0282Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_pairs_all : sliceLedger (List.range w150D6Packet0282Packet.geometry.faces.length) w150D6Packet0282Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0282_pairs01, w150D6Packet0282_pairs02, w150D6Packet0282_pairs03, w150D6Packet0282_pairs04, w150D6Packet0282_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_volumes01 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_volumes02 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_volumes03 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_volumes04 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_volumes05 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_volumes06 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_volumes07 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_volumes_all : sliceLedger (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0282_volumes01, w150D6Packet0282_volumes02, w150D6Packet0282_volumes03, w150D6Packet0282_volumes04, w150D6Packet0282_volumes05, w150D6Packet0282_volumes06, w150D6Packet0282_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0282 : List (ChamberPacket 5) := [w150D6Packet0282Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_checked : w150D6Packet0282.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0282_misc w150D6Packet0282_vertices_all_standard w150D6Packet0282_planes_all w150D6Packet0282_pairs_all w150D6Packet0282_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0282_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0282) 32651735040000000000000 6970406400 = true := by decide +kernel

end Goldbach.DS7.Finite

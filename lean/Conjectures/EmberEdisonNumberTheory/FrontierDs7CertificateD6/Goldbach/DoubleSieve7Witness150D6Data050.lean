import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data022
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data023

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data050 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0059 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4659, 5532, 5868, 6234, 6402, 7305], 10⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 600, 600, 600, 600, 744], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨0, 7164⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7164⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0072 w150MassD6Chunk0072_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0072 w150MassD6Chunk0072_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0072 w150MassD6Chunk0072_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0072 w150MassD6Chunk0072_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710374718914951510523189816256670685366195896943739662237696⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0059_fast : w150D6Packet0059.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0059_checked : w150D6Packet0059.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0059_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0059_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0059) 32651735040000000000000 1712345767200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0060Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7521, 8571, 9555, 9729, 10119, 12105], 16⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![456, 600, 600, 600, 600, 744], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![456, 558, 600, 600, 600, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 1, 8, 7, 3, 4], ![0, 9, 10, 11, 1, 2], ![0, 9, 10, 11, 12, 2], ![0, 9, 10, 13, 12, 2], ![0, 9, 14, 13, 12, 2], ![0, 10, 1, 2, 3, 6], ![0, 10, 1, 2, 7, 3], ![0, 10, 1, 8, 7, 3], ![0, 10, 15, 1, 2, 6], ![0, 10, 15, 11, 1, 2], ![0, 10, 15, 11, 12, 2], ![0, 10, 13, 2, 3, 6], ![0, 10, 13, 2, 7, 3], ![0, 10, 13, 15, 3, 6], ![0, 10, 13, 15, 2, 6], ![0, 10, 13, 15, 12, 2]], [
      ⟨⟨![⟨7, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2388⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 23436⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 23436⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [4, 12], [5, 13]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 4104⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 37584⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨61020, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨37764, 0⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨21, 0⟩, ⟨13, 0⟩], ⟨37764, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47340⟩⟩, [8, 9, 10, 14, 15], [11, 12, 13, 17, 18]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 30⟩, ⟨0, 4⟩, ⟨0, 34⟩, ⟨0, 13⟩], ⟨0, 37764⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 56916⟩⟩, [11, 17], [12, 13, 18]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩], ⟨18972, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 30⟩, ⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩], ⟨0, 37764⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 56916⟩⟩, [16], [17, 18]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 11, 11, 11, 12, 12, 12, 12, 12], [10, 11, 11, 11, 12, 12, 12, 12, 12], [11, 11, 11, 12, 12, 12, 12, 12], [13, 13, 14, 14, 14, 14, 14], [5, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14], [9, 15, 11, 11], [15, 11, 11], [16, 16], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710374718914951555124680213315381667237175983437469267787776⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_misc : w150D6Packet0060Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_vertices01 : sliceAll w150D6Packet0060Packet.geometry.vertices (fastVertexTest w150D6Packet0060Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_vertices02 : sliceAll w150D6Packet0060Packet.geometry.vertices (fastVertexTest w150D6Packet0060Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_vertices03 : sliceAll w150D6Packet0060Packet.geometry.vertices (fastVertexTest w150D6Packet0060Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_vertices04 : sliceAll w150D6Packet0060Packet.geometry.vertices (fastVertexTest w150D6Packet0060Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_vertices_all : sliceLedger w150D6Packet0060Packet.geometry.vertices (fastVertexTest w150D6Packet0060Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0060_vertices01, w150D6Packet0060_vertices02, w150D6Packet0060_vertices03, w150D6Packet0060_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_vertices_all_standard : sliceLedger w150D6Packet0060Packet.geometry.vertices (w150D6Packet0060Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0060_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_planes01 : sliceAll w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_planes02 : sliceAll w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_planes03 : sliceAll w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_planes04 : sliceAll w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_planes05 : sliceAll w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_planes06 : sliceAll w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 15 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_planes_all : sliceLedger w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0060_planes01, w150D6Packet0060_planes02, w150D6Packet0060_planes03, w150D6Packet0060_planes04, w150D6Packet0060_planes05, w150D6Packet0060_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_pairs01 : sliceAll (List.range w150D6Packet0060Packet.geometry.faces.length) w150D6Packet0060Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_pairs02 : sliceAll (List.range w150D6Packet0060Packet.geometry.faces.length) w150D6Packet0060Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_pairs03 : sliceAll (List.range w150D6Packet0060Packet.geometry.faces.length) w150D6Packet0060Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_pairs04 : sliceAll (List.range w150D6Packet0060Packet.geometry.faces.length) w150D6Packet0060Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_pairs05 : sliceAll (List.range w150D6Packet0060Packet.geometry.faces.length) w150D6Packet0060Packet.pairTests 16 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_pairs_all : sliceLedger (List.range w150D6Packet0060Packet.geometry.faces.length) w150D6Packet0060Packet.pairTests 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0060_pairs01, w150D6Packet0060_pairs02, w150D6Packet0060_pairs03, w150D6Packet0060_pairs04, w150D6Packet0060_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_volumes01 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_volumes02 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_volumes03 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_volumes04 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_volumes05 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_volumes06 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_volumes07 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_volumes_all : sliceLedger (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0060_volumes01, w150D6Packet0060_volumes02, w150D6Packet0060_volumes03, w150D6Packet0060_volumes04, w150D6Packet0060_volumes05, w150D6Packet0060_volumes06, w150D6Packet0060_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0060 : List (ChamberPacket 5) := [w150D6Packet0060Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_checked : w150D6Packet0060.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0060_misc w150D6Packet0060_vertices_all_standard w150D6Packet0060_planes_all w150D6Packet0060_pairs_all w150D6Packet0060_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0060_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0060) 32651735040000000000000 2742439388400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0061Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8227, 9529, 9847, 10021, 10427, 13149], 17⟩, [⟨![912, 1179, 1179, 1179, 1179, 1572], 2⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 600, 600, 600, 600, 744], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![456, 558, 600, 600, 600, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![456, 566, 566, 566, 660, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 3], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 8, 5], ![0, 1, 2, 9, 4, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 6, 7, 3], ![0, 1, 10, 6, 3, 5], ![0, 1, 10, 6, 8, 5], ![0, 1, 10, 7, 3, 11], ![0, 12, 1, 3, 4, 5], ![0, 12, 1, 10, 3, 5], ![0, 12, 1, 10, 3, 11], ![0, 12, 13, 1, 10, 11], ![0, 14, 10, 6, 7, 3], ![0, 14, 10, 6, 3, 5], ![0, 14, 10, 6, 8, 5], ![0, 14, 10, 7, 3, 11], ![0, 14, 12, 10, 3, 5], ![0, 14, 12, 10, 3, 11], ![0, 14, 12, 13, 10, 11], ![0, 14, 15, 7, 3, 11], ![0, 14, 15, 12, 3, 11], ![0, 14, 15, 12, 13, 11]], [
      ⟨⟨![⟨21, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨9576, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [0, 2, 7, 15], [3, 4, 5, 8, 16]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 34⟩, ⟨0, 26⟩], ⟨0, 61164⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17], [10, 11, 12, 13, 18, 19, 20]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 26⟩], ⟨0, 61164⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 3192⟩⟩, [1, 6, 14], [2, 7, 15]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7752⟩⟩, [1, 6, 14], [3, 8, 16]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 30⟩, ⟨30, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨0, 23256⟩⟩, [1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨0, 4104⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 20⟩, ⟨0, 10⟩, ⟨0, 10⟩], ⟨0, 20388⟩⟩, [6, 7, 8, 14, 15, 16], [9, 17]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨42, 0⟩], ⟨99324, 0⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 18864⟩⟩, [10, 11, 12, 18, 19], [13, 20]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨99324, 0⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨99324, 0⟩⟩, [11, 18], [12, 19]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 30⟩], ⟨0, 61164⟩⟩, [14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩, ⟨34, 0⟩], ⟨99324, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 16⟩, ⟨0, 42⟩], ⟨0, 118188⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨0, 8⟩, ⟨0, 21⟩], ⟨0, 59094⟩⟩, [22], [23]⟩]⟩,
    [[0, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 7, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 7, 7, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [5, 6, 9, 3, 3, 3, 14, 14, 14], [1, 9, 3, 3, 3, 14, 14, 14], [9, 3, 3, 3, 14, 14, 14], [3, 3, 3, 14, 14, 14], [13, 11, 15, 15, 15], [11, 15, 15, 15], [15, 15, 15], [16, 16], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710374718914951555298904784529865053213570328876222550900736⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_misc : w150D6Packet0061Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_vertices01 : sliceAll w150D6Packet0061Packet.geometry.vertices (fastVertexTest w150D6Packet0061Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_vertices02 : sliceAll w150D6Packet0061Packet.geometry.vertices (fastVertexTest w150D6Packet0061Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_vertices03 : sliceAll w150D6Packet0061Packet.geometry.vertices (fastVertexTest w150D6Packet0061Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_vertices04 : sliceAll w150D6Packet0061Packet.geometry.vertices (fastVertexTest w150D6Packet0061Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_vertices_all : sliceLedger w150D6Packet0061Packet.geometry.vertices (fastVertexTest w150D6Packet0061Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0061_vertices01, w150D6Packet0061_vertices02, w150D6Packet0061_vertices03, w150D6Packet0061_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_vertices_all_standard : sliceLedger w150D6Packet0061Packet.geometry.vertices (w150D6Packet0061Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0061_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_planes01 : sliceAll w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_planes02 : sliceAll w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_planes03 : sliceAll w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_planes04 : sliceAll w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_planes05 : sliceAll w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_planes06 : sliceAll w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_planes_all : sliceLedger w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0061_planes01, w150D6Packet0061_planes02, w150D6Packet0061_planes03, w150D6Packet0061_planes04, w150D6Packet0061_planes05, w150D6Packet0061_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_pairs01 : sliceAll (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_pairs02 : sliceAll (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_pairs03 : sliceAll (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_pairs04 : sliceAll (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_pairs05 : sliceAll (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_pairs06 : sliceAll (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_pairs_all : sliceLedger (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0061_pairs01, w150D6Packet0061_pairs02, w150D6Packet0061_pairs03, w150D6Packet0061_pairs04, w150D6Packet0061_pairs05, w150D6Packet0061_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_volumes01 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_volumes02 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_volumes03 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_volumes04 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_volumes05 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_volumes06 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_volumes07 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_volumes08 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_volumes_all : sliceLedger (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0061_volumes01, w150D6Packet0061_volumes02, w150D6Packet0061_volumes03, w150D6Packet0061_volumes04, w150D6Packet0061_volumes05, w150D6Packet0061_volumes06, w150D6Packet0061_volumes07, w150D6Packet0061_volumes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0061 : List (ChamberPacket 5) := [w150D6Packet0061Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_checked : w150D6Packet0061.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0061_misc w150D6Packet0061_vertices_all_standard w150D6Packet0061_planes_all w150D6Packet0061_pairs_all w150D6Packet0061_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0061_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0061) 32651735040000000000000 1381172974200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0062 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3114, 3144, 3159, 3527, 3950, 4706], 6⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722242144119921664113612578974233740634016930011724241465077875416319354419229491200⟩,
  ⟨⟨⟨![5787, 5895, 5949, 6239, 7172, 8558], 11⟩, [⟨![1077, 1077, 1077, 1077, 1320, 1572], 2⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨73236, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 22440⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨11, by decide⟩],
    161390602950985728260060282036213558722242144119921657373625912186573791967263158256816573055791769781176234143343706112⟩,
  ⟨⟨⟨![2801, 2879, 3635, 3713, 3934, 4638], 6⟩, [⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨12, by decide⟩],
    161390602950985728260060282036213558722242144119921664113702567504712244089447105664324132087433142389625750965211627520⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0062_fast : w150D6Packet0062.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0062_checked : w150D6Packet0062.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0062_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0062_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0062) 32651735040000000000000 270672597000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0063 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5357, 5489, 6341, 6695, 7168, 8550], 11⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 1, 2, 4, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 10, 5]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨13, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨10824, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨28680, 0⟩⟩, [0], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2232, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨55404, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 9⟩], ⟨0, 29016⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 9⟩], ⟨0, 29016⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1], [2, 2, 2, 2], [3, 3, 3], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722242144119921664113599723469879668711812420090414297680871721398023653323263967232⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0063_fast : w150D6Packet0063.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0063_checked : w150D6Packet0063.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0063_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0063_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0063) 32651735040000000000000 424466811000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0064 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5107, 5191, 5380, 5927, 6563, 7832], 10⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722242144119921664113599723469879668711812594314985512164257697792369092076547080192⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0064_fast : w150D6Packet0064.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0064_checked : w150D6Packet0064.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0064_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0064_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0064) 32651735040000000000000 8305594200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0065Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8432, 8696, 9893, 10118, 10891, 13170], 17⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 7, 8, 6, 5], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 3, 6, 5], ![0, 1, 9, 8, 6, 5], ![0, 1, 9, 10, 11, 8], ![0, 1, 9, 10, 4, 5], ![0, 1, 9, 10, 8, 5], ![0, 12, 9, 3, 4, 5], ![0, 12, 9, 3, 6, 5], ![0, 12, 9, 8, 6, 5], ![0, 12, 9, 10, 11, 8], ![0, 12, 9, 10, 4, 5], ![0, 12, 9, 10, 8, 5], ![0, 12, 13, 10, 11, 8], ![0, 12, 13, 10, 4, 5], ![0, 12, 13, 10, 8, 5], ![0, 12, 13, 14, 11, 8], ![0, 12, 13, 15, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [0, 4, 10], [1, 5, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2232⟩⟩, [0, 1, 2, 4, 5, 10, 11], [3, 6, 12]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 26⟩], ⟨0, 66960⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46872⟩⟩, [3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 26⟩], ⟨0, 66960⟩⟩, [4, 5, 10, 11], [7, 8, 9, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 25⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46872⟩⟩, [6, 12], [7, 8, 9, 13, 14, 15]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨26, 0⟩], ⟨29016, 0⟩⟩, [7, 13, 16], [8, 14, 17]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 8⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [7, 13, 16], [9, 15, 18]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 8⟩], ⟨0, 8928⟩⟩, [8, 14, 17], [9, 15, 18]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨8, 0⟩, ⟨0, 17⟩], ⟨0, 33120⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨8, 0⟩], ⟨0, 44520⟩⟩, [16, 17, 18], [20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [19], [20]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 2, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 2, 6, 6, 6, 11, 11, 11, 11, 11], [2, 6, 6, 6, 11, 11, 11, 11, 11], [7, 7, 7, 11, 11, 11, 11, 11], [8, 9, 11, 11, 11, 11, 11], [10, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11], [8, 9, 12, 13], [10, 12, 13], [12, 13], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921657373613056682219720045058648335506629271585615762880533047378182144⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_misc : w150D6Packet0065Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_vertices01 : sliceAll w150D6Packet0065Packet.geometry.vertices (fastVertexTest w150D6Packet0065Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_vertices02 : sliceAll w150D6Packet0065Packet.geometry.vertices (fastVertexTest w150D6Packet0065Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_vertices03 : sliceAll w150D6Packet0065Packet.geometry.vertices (fastVertexTest w150D6Packet0065Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_vertices04 : sliceAll w150D6Packet0065Packet.geometry.vertices (fastVertexTest w150D6Packet0065Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_vertices_all : sliceLedger w150D6Packet0065Packet.geometry.vertices (fastVertexTest w150D6Packet0065Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0065_vertices01, w150D6Packet0065_vertices02, w150D6Packet0065_vertices03, w150D6Packet0065_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_vertices_all_standard : sliceLedger w150D6Packet0065Packet.geometry.vertices (w150D6Packet0065Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0065_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_planes01 : sliceAll w150D6Packet0065Packet.geometry.planes (fun G => G.check w150D6Packet0065Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_planes02 : sliceAll w150D6Packet0065Packet.geometry.planes (fun G => G.check w150D6Packet0065Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_planes03 : sliceAll w150D6Packet0065Packet.geometry.planes (fun G => G.check w150D6Packet0065Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_planes04 : sliceAll w150D6Packet0065Packet.geometry.planes (fun G => G.check w150D6Packet0065Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_planes05 : sliceAll w150D6Packet0065Packet.geometry.planes (fun G => G.check w150D6Packet0065Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_planes_all : sliceLedger w150D6Packet0065Packet.geometry.planes (fun G => G.check w150D6Packet0065Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0065_planes01, w150D6Packet0065_planes02, w150D6Packet0065_planes03, w150D6Packet0065_planes04, w150D6Packet0065_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_pairs01 : sliceAll (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_pairs02 : sliceAll (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_pairs03 : sliceAll (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_pairs04 : sliceAll (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_pairs05 : sliceAll (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_pairs06 : sliceAll (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 20 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_pairs_all : sliceLedger (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0065_pairs01, w150D6Packet0065_pairs02, w150D6Packet0065_pairs03, w150D6Packet0065_pairs04, w150D6Packet0065_pairs05, w150D6Packet0065_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_volumes01 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_volumes02 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_volumes03 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_volumes04 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_volumes05 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_volumes06 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_volumes07 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_volumes_all : sliceLedger (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0065_volumes01, w150D6Packet0065_volumes02, w150D6Packet0065_volumes03, w150D6Packet0065_volumes04, w150D6Packet0065_volumes05, w150D6Packet0065_volumes06, w150D6Packet0065_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0065 : List (ChamberPacket 5) := [w150D6Packet0065Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_checked : w150D6Packet0065.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0065_misc w150D6Packet0065_vertices_all_standard w150D6Packet0065_planes_all w150D6Packet0065_pairs_all w150D6Packet0065_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0065_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0065) 32651735040000000000000 945693427500 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0066Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10768, 11062, 11809, 12227, 13430, 16304], 21⟩, [⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 13, 3, 4, 5], ![0, 9, 13, 14, 3, 5], ![0, 9, 13, 14, 15, 3], ![0, 9, 13, 14, 12, 5], ![0, 9, 13, 11, 4, 5], ![0, 9, 13, 11, 12, 5], ![0, 16, 1, 2, 4, 5], ![0, 16, 1, 7, 4, 5], ![0, 16, 1, 7, 8, 5], ![0, 16, 10, 2, 4, 5], ![0, 16, 10, 11, 4, 5], ![0, 16, 10, 11, 12, 5], ![0, 16, 17, 7, 4, 5], ![0, 16, 17, 7, 8, 5], ![0, 16, 17, 11, 4, 5], ![0, 16, 17, 11, 12, 5], ![0, 16, 17, 18, 8, 5], ![0, 16, 17, 18, 12, 5], ![0, 16, 1, 6, 7, 8], ![0, 16, 19, 6, 7, 8], ![0, 16, 19, 17, 7, 8], ![0, 16, 19, 17, 18, 8]], [
      ⟨⟨![⟨0, 201⟩, ⟨0, 201⟩, ⟨0, 266⟩, ⟨0, 221⟩, ⟨0, 221⟩], ⟨0, 626724⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2232, 0⟩⟩, [0, 1, 2, 3, 4, 8], [5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 5⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 1932⟩⟩, [0, 1, 2, 3], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨20, 0⟩, ⟨0, 45⟩, ⟨0, 221⟩, ⟨0, 0⟩], ⟨0, 133452⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨0, 32⟩, ⟨0, 45⟩, ⟨0, 221⟩, ⟨0, 0⟩], ⟨0, 133452⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46872⟩⟩, [4], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 17460⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 24444⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 8928⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 26⟩], ⟨0, 66960⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 8928⟩⟩, [6, 12, 18, 22], [7, 13, 19, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 25⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46872⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨8, 0⟩], ⟨8928, 0⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨34, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨26, 0⟩], ⟨66960, 0⟩⟩, [9, 10, 11], [12, 13]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨26, 0⟩], ⟨29016, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 117⟩, ⟨0, 221⟩, ⟨0, 72⟩], ⟨0, 294156⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨52, 0⟩, ⟨273, 0⟩, ⟨221, 0⟩, ⟨120, 0⟩], ⟨412884, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 18822⟩⟩, [14, 15, 16], [20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 8⟩], ⟨0, 19788⟩⟩, [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 104⟩, ⟨0, 117⟩, ⟨0, 221⟩, ⟨0, 72⟩], ⟨0, 294156⟩⟩, [15, 20], [16, 21]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 28716⟩⟩, [17, 18, 19], [20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨9894, 0⟩⟩, [20, 21, 24], [22, 23, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 18822⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 28716⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 201⟩, ⟨0, 305⟩, ⟨0, 136⟩], ⟨0, 407820⟩⟩, [26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨5, 0⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [27], [28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨5, 0⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [28], [29]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [9, 9, 10, 10, 10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [11, 10, 10, 10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [10, 10, 10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [12, 12, 12, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [13, 14, 15, 15, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [16, 15, 15, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [15, 15, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20], [21, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20], [18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20], [9, 9, 22, 22, 22, 22, 22, 22, 20, 20, 20, 20], [11, 22, 22, 22, 22, 22, 22, 20, 20, 20, 20], [22, 22, 22, 22, 22, 22, 20, 20, 20, 20], [21, 23, 23, 24, 24, 20, 20, 20, 20], [23, 23, 24, 24, 20, 20, 20, 20], [11, 25, 25, 20, 20, 20, 20], [25, 25, 20, 20, 20, 20], [23, 20, 20, 20, 20], [20, 20, 20, 20], [26, 26, 26], [27, 27], [28], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921657373613056682219720045058822560077843754971592157225971800661295104⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_misc : w150D6Packet0066Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_vertices01 : sliceAll w150D6Packet0066Packet.geometry.vertices (fastVertexTest w150D6Packet0066Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_vertices02 : sliceAll w150D6Packet0066Packet.geometry.vertices (fastVertexTest w150D6Packet0066Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_vertices03 : sliceAll w150D6Packet0066Packet.geometry.vertices (fastVertexTest w150D6Packet0066Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_vertices04 : sliceAll w150D6Packet0066Packet.geometry.vertices (fastVertexTest w150D6Packet0066Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_vertices05 : sliceAll w150D6Packet0066Packet.geometry.vertices (fastVertexTest w150D6Packet0066Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_vertices_all : sliceLedger w150D6Packet0066Packet.geometry.vertices (fastVertexTest w150D6Packet0066Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0066_vertices01, w150D6Packet0066_vertices02, w150D6Packet0066_vertices03, w150D6Packet0066_vertices04, w150D6Packet0066_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_vertices_all_standard : sliceLedger w150D6Packet0066Packet.geometry.vertices (w150D6Packet0066Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0066_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_planes01 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_planes02 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_planes03 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_planes04 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_planes05 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_planes06 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_planes07 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_planes08 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_planes09 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_planes10 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 27 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_planes_all : sliceLedger w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0066_planes01, w150D6Packet0066_planes02, w150D6Packet0066_planes03, w150D6Packet0066_planes04, w150D6Packet0066_planes05, w150D6Packet0066_planes06, w150D6Packet0066_planes07, w150D6Packet0066_planes08, w150D6Packet0066_planes09, w150D6Packet0066_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_pairs01 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_pairs02 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_pairs03 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_pairs04 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_pairs05 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_pairs06 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_pairs07 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_pairs08 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_pairs_all : sliceLedger (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0066_pairs01, w150D6Packet0066_pairs02, w150D6Packet0066_pairs03, w150D6Packet0066_pairs04, w150D6Packet0066_pairs05, w150D6Packet0066_pairs06, w150D6Packet0066_pairs07, w150D6Packet0066_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_volumes01 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_volumes02 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_volumes03 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_volumes04 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_volumes05 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_volumes06 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_volumes07 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_volumes08 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_volumes09 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_volumes10 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_volumes_all : sliceLedger (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0066_volumes01, w150D6Packet0066_volumes02, w150D6Packet0066_volumes03, w150D6Packet0066_volumes04, w150D6Packet0066_volumes05, w150D6Packet0066_volumes06, w150D6Packet0066_volumes07, w150D6Packet0066_volumes08, w150D6Packet0066_volumes09, w150D6Packet0066_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0066 : List (ChamberPacket 5) := [w150D6Packet0066Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_checked : w150D6Packet0066.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0066_misc w150D6Packet0066_vertices_all_standard w150D6Packet0066_planes_all w150D6Packet0066_pairs_all w150D6Packet0066_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0066_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0066) 32651735040000000000000 811900106100 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0067 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6201, 6890, 7124, 8229, 8398, 9958], 13⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 3, 5], ![0, 8, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722242144119921664110308714355237256627457880234902537959924378686669999866961199104⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0067_fast : w150D6Packet0067.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0067_checked : w150D6Packet0067.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0067_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0067_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0067) 32651735040000000000000 584652809520 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0068 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9657, 10337, 11198, 12453, 12913, 15442], 20⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 7, 5], ![0, 8, 1, 6, 7, 5], ![0, 8, 9, 10, 11, 12], ![0, 8, 9, 11, 13, 1], ![0, 8, 9, 11, 12, 13], ![0, 8, 11, 1, 6, 7], ![0, 8, 11, 14, 1, 7], ![0, 8, 11, 14, 13, 1], ![0, 8, 11, 14, 12, 13], ![0, 15, 1, 2, 3, 6], ![0, 15, 1, 2, 6, 7], ![0, 15, 11, 1, 3, 6], ![0, 15, 11, 1, 6, 7], ![0, 15, 11, 14, 1, 7], ![0, 15, 11, 14, 13, 1], ![0, 15, 11, 14, 12, 13]], [
      ⟨⟨![⟨8, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 15288⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 9⟩], ⟨0, 12648⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2], [11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [3], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 50124⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨29832, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34296, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 8⟩], ⟨0, 19788⟩⟩, [5, 8, 9, 15, 16], [6, 10, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 17556⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 299⟩, ⟨0, 0⟩, ⟨0, 331⟩, ⟨0, 136⟩], ⟨0, 437268⟩⟩, [7], [10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 24252⟩⟩, [8, 15], [9, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 29⟩], ⟨0, 46728⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [11, 12], [14, 15, 16, 17]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨22, 0⟩], ⟨60168, 0⟩⟩, [13], [14, 15, 16, 17]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 5⟩, ⟨4, 0⟩], ⟨9516, 0⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨64, 0⟩, ⟨0, 125⟩, ⟨96, 0⟩, ⟨0, 157⟩, ⟨0, 40⟩], ⟨0, 101964⟩⟩, [14], [17]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6], [7, 7, 8, 8, 8, 8, 6, 6, 6, 6, 6, 6, 6], [9, 8, 8, 8, 8, 6, 6, 6, 6, 6, 6, 6], [8, 8, 8, 8, 6, 6, 6, 6, 6, 6, 6], [10, 10, 11, 6, 6, 6, 6, 6, 6, 6], [12, 9, 6, 6, 6, 6, 6, 6, 6], [9, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6], [13, 14, 15, 15, 15, 15], [14, 15, 15, 15, 15], [16, 16, 16, 16], [17, 17, 18], [12, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722242144119921664110308714355237256627502481725299596670906249666756493596566749184⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0068_fast : w150D6Packet0068.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0068_checked : w150D6Packet0068.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0068_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0068_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0068) 32651735040000000000000 1146548046960 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0069 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9943, 10614, 10776, 12215, 12864, 15588], 20⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 8, 6], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 9, 6, 7], ![0, 1, 9, 6, 7, 10], ![0, 11, 1, 3, 4, 5], ![0, 11, 1, 4, 6, 7], ![0, 11, 1, 4, 8, 6], ![0, 11, 1, 4, 5, 7], ![0, 11, 1, 6, 7, 10], ![0, 11, 12, 6, 7, 10], ![0, 11, 12, 13, 7, 10], ![0, 11, 12, 13, 14, 10], ![0, 11, 12, 1, 8, 6], ![0, 11, 12, 1, 6, 10], ![0, 11, 12, 14, 1, 10]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨29, 0⟩], ⟨27756, 0⟩⟩, [0], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 29⟩], ⟨0, 46728⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩], ⟨12576, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 25⟩, ⟨0, 43⟩, ⟨0, 34⟩, ⟨0, 51⟩], ⟨0, 106896⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 21⟩, ⟨0, 3⟩, ⟨0, 12⟩, ⟨5, 0⟩], ⟨0, 22548⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨38592, 0⟩⟩, [6], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨67, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨10, 0⟩], ⟨77184, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 442⟩, ⟨0, 397⟩, ⟨0, 317⟩, ⟨0, 0⟩, ⟨0, 85⟩], ⟨0, 656064⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨212, 0⟩, ⟨167, 0⟩, ⟨87, 0⟩, ⟨0, 230⟩, ⟨0, 145⟩], ⟨8844, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨232, 0⟩, ⟨167, 0⟩, ⟨87, 0⟩, ⟨0, 210⟩, ⟨0, 145⟩], ⟨31164, 0⟩⟩, [7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨6, 0⟩, ⟨0, 10⟩, ⟨0, 5⟩], ⟨10452, 0⟩⟩, [7, 8, 9, 10], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 38592⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 116⟩, ⟨0, 181⟩, ⟨0, 261⟩, ⟨0, 558⟩, ⟨0, 493⟩], ⟨0, 948108⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨29, 0⟩], ⟨48156, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 9⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 34⟩, ⟨0, 29⟩], ⟨0, 57084⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 18⟩, ⟨0, 34⟩, ⟨0, 29⟩], ⟨0, 57084⟩⟩, [14, 15], [16]⟩]⟩,
    [[0, 0, 0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 7, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 11, 12, 13, 13, 13, 14, 14, 14], [15, 12, 13, 13, 13, 14, 14, 14], [12, 13, 13, 13, 14, 14, 14], [13, 13, 13, 14, 14, 14], [16, 16, 17, 17, 17], [18, 17, 17, 17], [17, 17, 17], [19, 20], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119921664110308714355237256627502655949870811154292226061101932349849862144⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0069_fast : w150D6Packet0069.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0069_checked : w150D6Packet0069.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0069_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0069_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0069) 32651735040000000000000 80527196520 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0070 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5341, 5956, 6112, 6857, 7065, 8269], 11⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2232⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722242144119921657370322047567577307960704108479994869550638273051526879591075414016⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0070_fast : w150D6Packet0070.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0070_checked : w150D6Packet0070.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0070_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0070_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0070) 32651735040000000000000 606306617280 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0071Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10807, 11608, 12496, 13403, 14085, 16801], 22⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 7, 1, 2, 3, 4], ![0, 7, 1, 2, 6, 4], ![0, 7, 8, 9, 10, 1], ![0, 7, 8, 9, 11, 10], ![0, 7, 8, 12, 9, 11], ![0, 7, 8, 13, 10, 1], ![0, 7, 9, 1, 3, 4], ![0, 7, 9, 14, 1, 4], ![0, 7, 9, 14, 10, 1], ![0, 7, 9, 14, 11, 10], ![0, 7, 15, 1, 2, 3], ![0, 7, 15, 9, 1, 3], ![0, 7, 15, 8, 9, 1], ![0, 7, 15, 8, 12, 9], ![0, 16, 8, 9, 10, 1], ![0, 16, 8, 9, 11, 10], ![0, 16, 8, 12, 9, 11], ![0, 16, 8, 13, 10, 1], ![0, 16, 17, 12, 9, 11]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2232, 0⟩⟩, [0, 16, 17], [1, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨17, 0⟩, ⟨21, 0⟩], ⟨39528, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [2, 3], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 35064⟩⟩, [2, 3], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 153⟩, ⟨0, 36⟩, ⟨0, 101⟩, ⟨0, 36⟩], ⟨0, 176652⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨68, 0⟩, ⟨0, 36⟩, ⟨81, 0⟩, ⟨0, 49⟩, ⟨0, 153⟩], ⟨0, 65268⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨9, 0⟩], ⟨0, 2988⟩⟩, [4, 5], [7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨20148, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 9⟩], ⟨32004, 0⟩⟩, [4, 5, 6, 7], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨9, 0⟩], ⟨1476, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 26988⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 347⟩, ⟨0, 48⟩, ⟨0, 331⟩, ⟨0, 136⟩], ⟨0, 512724⟩⟩, [8], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 24252⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 8⟩], ⟨0, 19788⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 36⟩, ⟨0, 23⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 44640⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 25⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 65844⟩⟩, [12], [14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 27900⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 23436⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 13⟩, ⟨0, 8⟩], ⟨0, 32364⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 42408⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 56556⟩⟩, [16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩], ⟨62496, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [3, 2, 2, 2, 2, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6], [2, 2, 2, 2, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6], [7, 8, 9, 10, 10, 10, 10, 11, 11, 11, 11, 6, 6, 6, 6, 6], [8, 9, 10, 10, 10, 10, 11, 11, 11, 11, 6, 6, 6, 6, 6], [12, 10, 10, 10, 10, 11, 11, 11, 11, 6, 6, 6, 6, 6], [10, 10, 10, 10, 11, 11, 11, 11, 6, 6, 6, 6, 6], [13, 13, 14, 15, 15, 15, 15, 6, 6, 6, 6, 6], [16, 17, 15, 15, 15, 15, 6, 6, 6, 6, 6], [17, 15, 15, 15, 15, 6, 6, 6, 6, 6], [15, 15, 15, 15, 6, 6, 6, 6, 6], [18, 19, 19, 6, 6, 6, 6, 6], [20, 20, 6, 6, 6, 6, 6], [21, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6], [22, 23, 0, 24], [23, 0, 24], [25, 24], [24], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722242144119921657370322047567577307960748709970391928261620144031613373320680964096⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_misc : w150D6Packet0071Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_vertices01 : sliceAll w150D6Packet0071Packet.geometry.vertices (fastVertexTest w150D6Packet0071Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_vertices02 : sliceAll w150D6Packet0071Packet.geometry.vertices (fastVertexTest w150D6Packet0071Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_vertices03 : sliceAll w150D6Packet0071Packet.geometry.vertices (fastVertexTest w150D6Packet0071Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_vertices04 : sliceAll w150D6Packet0071Packet.geometry.vertices (fastVertexTest w150D6Packet0071Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_vertices05 : sliceAll w150D6Packet0071Packet.geometry.vertices (fastVertexTest w150D6Packet0071Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_vertices_all : sliceLedger w150D6Packet0071Packet.geometry.vertices (fastVertexTest w150D6Packet0071Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0071_vertices01, w150D6Packet0071_vertices02, w150D6Packet0071_vertices03, w150D6Packet0071_vertices04, w150D6Packet0071_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_vertices_all_standard : sliceLedger w150D6Packet0071Packet.geometry.vertices (w150D6Packet0071Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0071_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_planes01 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_planes02 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_planes03 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_planes04 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_planes05 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_planes06 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_planes07 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_planes08 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_planes09 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_planes_all : sliceLedger w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0071_planes01, w150D6Packet0071_planes02, w150D6Packet0071_planes03, w150D6Packet0071_planes04, w150D6Packet0071_planes05, w150D6Packet0071_planes06, w150D6Packet0071_planes07, w150D6Packet0071_planes08, w150D6Packet0071_planes09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_pairs01 : sliceAll (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_pairs02 : sliceAll (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_pairs03 : sliceAll (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_pairs04 : sliceAll (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_pairs05 : sliceAll (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_pairs06 : sliceAll (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 20 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_pairs_all : sliceLedger (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0071_pairs01, w150D6Packet0071_pairs02, w150D6Packet0071_pairs03, w150D6Packet0071_pairs04, w150D6Packet0071_pairs05, w150D6Packet0071_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_volumes01 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_volumes02 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_volumes03 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_volumes04 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_volumes05 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_volumes06 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_volumes07 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_volumes_all : sliceLedger (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0071_volumes01, w150D6Packet0071_volumes02, w150D6Packet0071_volumes03, w150D6Packet0071_volumes04, w150D6Packet0071_volumes05, w150D6Packet0071_volumes06, w150D6Packet0071_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0071 : List (ChamberPacket 5) := [w150D6Packet0071Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_checked : w150D6Packet0071.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0071_misc w150D6Packet0071_vertices_all_standard w150D6Packet0071_planes_all w150D6Packet0071_pairs_all w150D6Packet0071_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0071_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0071) 32651735040000000000000 2316217991040 = true := by decide +kernel

end Goldbach.DS7.Finite

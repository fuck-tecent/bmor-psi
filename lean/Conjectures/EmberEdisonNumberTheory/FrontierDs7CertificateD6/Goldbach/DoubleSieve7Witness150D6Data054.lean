import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data024
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data025

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data054 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0112Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10478, 10904, 12017, 12181, 12319, 17701], 21⟩, [⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![507, 507, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 8, 5, 6, 7], ![0, 9, 10, 11, 12, 13], ![0, 9, 14, 11, 12, 13], ![0, 9, 14, 15, 12, 13], ![0, 9, 14, 15, 16, 13], ![0, 14, 8, 5, 6, 7], ![0, 14, 17, 18, 16, 13], ![0, 14, 17, 15, 12, 13], ![0, 14, 17, 15, 16, 13], ![0, 14, 17, 5, 6, 7], ![0, 14, 17, 11, 12, 13], ![0, 14, 17, 18, 6, 7], ![0, 14, 17, 18, 11, 13], ![0, 14, 17, 18, 11, 7], ![0, 19, 17, 18, 16, 13], ![0, 19, 17, 15, 12, 13], ![0, 19, 17, 15, 16, 13], ![0, 19, 9, 10, 12, 13], ![0, 19, 9, 15, 12, 13], ![0, 19, 9, 15, 16, 13]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 19⟩, ⟨0, 15⟩], ⟨0, 42210⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 55⟩], ⟨0, 84420⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨12, 0⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 37548⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 58500⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 37548⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 24444⟩⟩, [0, 1, 2, 3], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 128⟩, ⟨0, 52⟩, ⟨0, 90⟩, ⟨195, 0⟩, ⟨195, 0⟩], ⟨78480, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨5232, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨8, 0⟩], ⟨396, 0⟩⟩, [4, 5, 6, 7], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 14⟩, ⟨1, 0⟩, ⟨17, 0⟩], ⟨4464, 0⟩⟩, [5, 20], [6, 7, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩], ⟨4464, 0⟩⟩, [6, 10, 18, 21], [7, 11, 19, 22]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨63, 0⟩, ⟨0, 67⟩, ⟨0, 130⟩, ⟨0, 13⟩], ⟨0, 54936⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 189⟩, ⟨0, 176⟩, ⟨0, 104⟩, ⟨0, 104⟩], ⟨0, 300384⟩⟩, [8], [12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 5⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 1932⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨102, 0⟩, ⟨0, 80⟩, ⟨0, 39⟩, ⟨0, 221⟩], ⟨0, 88944⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 77⟩, ⟨40, 0⟩, ⟨104, 0⟩, ⟨0, 0⟩], ⟨15456, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨867, 0⟩, ⟨0, 771⟩, ⟨0, 680⟩, ⟨0, 1924⟩, ⟨0, 1924⟩], ⟨0, 2584032⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨765, 0⟩, ⟨0, 3213⟩, ⟨0, 600⟩, ⟨0, 4160⟩, ⟨0, 1768⟩], ⟨0, 5106528⟩⟩, [12], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 102⟩, ⟨80, 0⟩, ⟨39, 0⟩, ⟨221, 0⟩], ⟨88944, 0⟩⟩, [13], [14, 15, 16]⟩,
      ⟨⟨![⟨1785, 0⟩, ⟨0, 1257⟩, ⟨0, 1400⟩, ⟨0, 3640⟩, ⟨0, 3952⟩], ⟨0, 4951392⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨255, 0⟩, ⟨0, 1071⟩, ⟨0, 200⟩, ⟨0, 520⟩, ⟨0, 1456⟩], ⟨0, 1702176⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨40, 0⟩, ⟨104, 0⟩, ⟨26, 0⟩], ⟨44472, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨14, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [17, 18, 19], [20, 21, 22]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 14, 15, 15, 15, 15, 15, 13, 13, 13, 13, 13, 13], [10, 15, 15, 15, 15, 15, 13, 13, 13, 13, 13, 13], [15, 15, 15, 15, 15, 13, 13, 13, 13, 13, 13], [16, 17, 17, 17, 13, 13, 13, 13, 13, 13], [18, 18, 18, 13, 13, 13, 13, 13, 13], [19, 20, 13, 13, 13, 13, 13, 13], [21, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [22, 22, 23, 23, 23], [10, 23, 23, 23], [23, 23, 23], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0153 w150MassD6Chunk0153_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722005001921163633805385583317948139307135380927528561610596411085937048249719324672⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_misc : w150D6Packet0112Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_vertices01 : sliceAll w150D6Packet0112Packet.geometry.vertices (fastVertexTest w150D6Packet0112Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_vertices02 : sliceAll w150D6Packet0112Packet.geometry.vertices (fastVertexTest w150D6Packet0112Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_vertices03 : sliceAll w150D6Packet0112Packet.geometry.vertices (fastVertexTest w150D6Packet0112Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_vertices04 : sliceAll w150D6Packet0112Packet.geometry.vertices (fastVertexTest w150D6Packet0112Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_vertices05 : sliceAll w150D6Packet0112Packet.geometry.vertices (fastVertexTest w150D6Packet0112Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_vertices_all : sliceLedger w150D6Packet0112Packet.geometry.vertices (fastVertexTest w150D6Packet0112Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0112_vertices01, w150D6Packet0112_vertices02, w150D6Packet0112_vertices03, w150D6Packet0112_vertices04, w150D6Packet0112_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_vertices_all_standard : sliceLedger w150D6Packet0112Packet.geometry.vertices (w150D6Packet0112Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0112_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_planes01 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_planes02 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_planes03 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_planes04 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_planes05 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_planes06 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_planes07 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_planes08 : sliceAll w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_planes_all : sliceLedger w150D6Packet0112Packet.geometry.planes (fun G => G.check w150D6Packet0112Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0112_planes01, w150D6Packet0112_planes02, w150D6Packet0112_planes03, w150D6Packet0112_planes04, w150D6Packet0112_planes05, w150D6Packet0112_planes06, w150D6Packet0112_planes07, w150D6Packet0112_planes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_pairs01 : sliceAll (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_pairs02 : sliceAll (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_pairs03 : sliceAll (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_pairs04 : sliceAll (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_pairs05 : sliceAll (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_pairs06 : sliceAll (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 20 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_pairs_all : sliceLedger (List.range w150D6Packet0112Packet.geometry.faces.length) w150D6Packet0112Packet.pairTests 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0112_pairs01, w150D6Packet0112_pairs02, w150D6Packet0112_pairs03, w150D6Packet0112_pairs04, w150D6Packet0112_pairs05, w150D6Packet0112_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_volumes01 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_volumes02 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_volumes03 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_volumes04 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_volumes05 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_volumes06 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_volumes07 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_volumes08 : sliceAll (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_volumes_all : sliceLedger (List.finRange w150D6Packet0112Packet.masses.length) (w150D6Packet0112Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0112_volumes01, w150D6Packet0112_volumes02, w150D6Packet0112_volumes03, w150D6Packet0112_volumes04, w150D6Packet0112_volumes05, w150D6Packet0112_volumes06, w150D6Packet0112_volumes07, w150D6Packet0112_volumes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0112 : List (ChamberPacket 5) := [w150D6Packet0112Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_checked : w150D6Packet0112.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0112_misc w150D6Packet0112_vertices_all_standard w150D6Packet0112_planes_all w150D6Packet0112_pairs_all w150D6Packet0112_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0112_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0112) 32651735040000000000000 747800545500 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0113 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2796, 3108, 3198, 3378, 3810, 5310], 6⟩, [⟨![456, 528, 528, 528, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722005001921163640545488351378539552250864115014428705504339591295571323172375494656⟩,
  ⟨⟨⟨![4771, 5089, 5356, 5692, 6221, 8871], 10⟩, [⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 9, 2]], [
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 16740⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0154 w150MassD6Chunk0154_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0155 w150MassD6Chunk0155_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0155 w150MassD6Chunk0155_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0155 w150MassD6Chunk0155_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0155 w150MassD6Chunk0155_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640545487949644028487503295229523905620213688960744823158949143379968⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0113_fast : w150D6Packet0113.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0113_checked : w150D6Packet0113.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0113_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0113_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0113) 32651735040000000000000 2519373844800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0114 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5831, 6221, 6308, 6916, 7309, 10615], 12⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 3], ![0, 1, 3, 4, 5, 8], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 3, 4], ![0, 9, 2, 6, 7, 3], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 2, 6, 4], ![0, 9, 10, 11, 2, 5]], [
      ⟨⟨![⟨17, 0⟩, ⟨30, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩], ⟨42552, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 15⟩], ⟨0, 40320⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3348⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 26928⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5], [6, 5, 5, 5], [5, 5, 5], [4, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0155 w150MassD6Chunk0155_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0156 w150MassD6Chunk0156_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0156 w150MassD6Chunk0156_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0156 w150MassD6Chunk0156_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0156 w150MassD6Chunk0156_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0156 w150MassD6Chunk0156_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640545385105609195912125660543949995785807127539753221061307195719680⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0114_fast : w150D6Packet0114.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0114_checked : w150D6Packet0114.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0114_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0114_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0114) 32651735040000000000000 1063396771200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0115 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5993, 6461, 6536, 6628, 7057, 10525], 12⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 3, 4, 8, 9], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 6, 5, 9], ![0, 10, 1, 4, 8, 9], ![0, 10, 1, 4, 5, 9], ![0, 10, 1, 2, 4, 5], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 26928⟩⟩, [0, 3, 4], [1, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 26928⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨8976, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [3, 6], [4, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 0, 3, 3, 3, 3], [0, 3, 3, 3, 3], [3, 3, 3, 3], [4, 5, 6], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0157 w150MassD6Chunk0157_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722005001921163633805398438821535963458906772195088117397841434118077941031309934592⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0115_fast : w150D6Packet0115.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0115_checked : w150D6Packet0115.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0115_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0115_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0115) 32651735040000000000000 550659384000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0116 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4622, 4889, 5822, 6080, 6439, 8148], 10⟩, [⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨13, 0⟩, ⟨47, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨9, 0⟩], ⟨72384, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨19164, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094139674415581090719602595676429482806726527457853177856000⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0116_fast : w150D6Packet0116.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0116_checked : w150D6Packet0116.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0116_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0116_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0116) 32651735040000000000000 1308906961200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0117 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7419, 7971, 8700, 9408, 10113, 13989], 16⟩, [⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 11, 12, 13, 8], ![0, 6, 11, 12, 8, 9], ![0, 6, 11, 8, 9, 10], ![0, 14, 15, 3, 4, 5], ![0, 14, 15, 13, 4, 5], ![0, 14, 15, 13, 8, 5], ![0, 14, 15, 12, 13, 8], ![0, 14, 15, 12, 8, 9], ![0, 14, 2, 3, 4, 5], ![0, 14, 11, 12, 13, 8], ![0, 14, 11, 12, 8, 9], ![0, 14, 11, 8, 9, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 10], [1, 2, 3, 4, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 8⟩], ⟨0, 12828⟩⟩, [0], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨15, 0⟩], ⟨37740, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨10500, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 39972⟩⟩, [2, 8, 11], [3, 9, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 37740⟩⟩, [2, 3, 11, 12], [4, 13]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 5568⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 2⟩], ⟨0, 26832⟩⟩, [5], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩], ⟨25656, 0⟩⟩, [5, 6, 7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21000⟩⟩, [5, 6, 7, 8, 9], [11, 12, 13]⟩,
      ⟨⟨![⟨68, 0⟩, ⟨0, 6⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 6⟩], ⟨0, 33216⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 23232⟩⟩, [6, 7], [8, 9]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 7, 8, 9, 9, 9], [10, 11, 11, 8, 9, 9, 9], [11, 11, 8, 9, 9, 9], [4, 8, 9, 9, 9], [8, 9, 9, 9], [0, 0, 0], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0160 w150MassD6Chunk0160_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0160 w150MassD6Chunk0160_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0160 w150MassD6Chunk0160_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0160 w150MassD6Chunk0160_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0160 w150MassD6Chunk0160_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094139674415581090893827166890912868783120872896606460968960⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0117_fast : w150D6Packet0117.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0117_checked : w150D6Packet0117.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0117_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0117_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0117) 32651735040000000000000 3485962526400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0118 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4706, 4973, 5783, 6125, 6355, 8058], 10⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨13, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨10824, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨5, 0⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨33084, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨11304, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0162 w150MassD6Chunk0162_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722005001921163640545372250104841840203456034028685842022921385734925360211230195712⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0118_fast : w150D6Packet0118.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0118_checked : w150D6Packet0118.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0118_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0118_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0118) 32651735040000000000000 600318961200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0119 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7544, 8168, 8564, 9577, 9904, 13843], 16⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 10, 9, 11], ![0, 6, 7, 10, 8, 9], ![0, 6, 1, 3, 4, 5], ![0, 6, 12, 7, 10, 11], ![0, 13, 7, 3, 4, 5], ![0, 13, 7, 8, 4, 5], ![0, 13, 7, 8, 9, 5], ![0, 13, 7, 10, 9, 11], ![0, 13, 7, 10, 8, 9], ![0, 13, 2, 3, 4, 5], ![0, 13, 14, 10, 9, 11], ![0, 13, 14, 10, 8, 9], ![0, 13, 14, 9, 11, 15]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 11⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 20484⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 6516⟩⟩, [0], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 168⟩, ⟨0, 120⟩, ⟨0, 320⟩, ⟨17, 0⟩], ⟨0, 338148⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 168⟩, ⟨0, 193⟩, ⟨0, 17⟩], ⟨0, 234360⟩⟩, [1], [4, 5]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨15, 0⟩, ⟨40, 0⟩, ⟨17, 0⟩], ⟨63612, 0⟩⟩, [1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 17⟩], ⟨0, 22320⟩⟩, [1, 2, 3, 4, 5], [7]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 23580⟩⟩, [1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 40⟩, ⟨0, 24⟩, ⟨0, 64⟩, ⟨0, 3⟩], ⟨0, 74772⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 1⟩], ⟨0, 10044⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩], ⟨36828, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 20⟩, ⟨0, 34⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 82584⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 33⟩, ⟨0, 15⟩, ⟨0, 50⟩, ⟨2, 0⟩], ⟨0, 60588⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 40⟩, ⟨0, 2⟩], ⟨0, 56700⟩⟩, [8], [11, 12]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨33, 0⟩, ⟨15, 0⟩, ⟨50, 0⟩, ⟨16, 0⟩], ⟨80676, 0⟩⟩, [8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 41436⟩⟩, [8, 9, 10, 11, 12], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 125⟩, ⟨0, 51⟩, ⟨0, 170⟩, ⟨0, 6⟩], ⟨0, 220284⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 2⟩], ⟨0, 43668⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩], ⟨60408, 0⟩⟩, [11, 14], [12, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 7632⟩⟩, [13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 15⟩], ⟨0, 58176⟩⟩, [14, 15], [16]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 3, 3, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 12, 12, 13, 14, 14, 14], [15, 16, 16, 13, 14, 14, 14], [16, 16, 13, 14, 14, 14], [17, 13, 14, 14, 14], [13, 14, 14, 14], [18, 18, 18], [17, 19], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0162 w150MassD6Chunk0162_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0162 w150MassD6Chunk0162_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0162 w150MassD6Chunk0162_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0162 w150MassD6Chunk0162_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0162 w150MassD6Chunk0162_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0163 w150MassD6Chunk0163_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0163 w150MassD6Chunk0163_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0163 w150MassD6Chunk0163_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0163 w150MassD6Chunk0163_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0163 w150MassD6Chunk0163_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0164 w150MassD6Chunk0164_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0164 w150MassD6Chunk0164_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0164 w150MassD6Chunk0164_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0164 w150MassD6Chunk0164_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0164 w150MassD6Chunk0164_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722005001921163640545372250104841840203456208253257056506307362129270798964513308672⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0119_fast : w150D6Packet0119.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0119_checked : w150D6Packet0119.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0119_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0119_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0119) 32651735040000000000000 2599455369600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0120 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6293, 6632, 7676, 7787, 8098, 10314], 13⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 4], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 9, 6, 7, 8, 4], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 2, 4, 5], ![0, 9, 10, 11, 8, 4], ![0, 9, 10, 7, 8, 4], ![0, 9, 10, 7, 4, 5]], [
      ⟨⟨![⟨9, 0⟩, ⟨5, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨33084, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨18936, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 19⟩, ⟨0, 15⟩], ⟨0, 42210⟩⟩, [1, 4, 8], [2, 5, 9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 5⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 30⟩], ⟨0, 56520⟩⟩, [1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨30, 0⟩], ⟨42372, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 38⟩, ⟨0, 30⟩], ⟨0, 70272⟩⟩, [7], [8, 9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 3, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [5, 5], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨11, by decide⟩],
    161390602950985728260060282036213558722005001921163633805385583317181891536702262273778173613635280099782239935344410624⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0120_fast : w150D6Packet0120.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0120_checked : w150D6Packet0120.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0120_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0120_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0120) 32651735040000000000000 130796742600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0121Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9299, 10073, 10853, 11005, 11389, 15781], 19⟩, [⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 4], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 9, 10, 11, 12, 13], ![0, 9, 10, 12, 14, 15], ![0, 9, 10, 12, 13, 15], ![0, 9, 16, 10, 14, 15], ![0, 17, 11, 12, 4, 5], ![0, 17, 11, 12, 13, 5], ![0, 17, 11, 3, 4, 5], ![0, 17, 2, 3, 4, 5], ![0, 17, 10, 11, 12, 13], ![0, 17, 10, 12, 14, 15], ![0, 17, 10, 12, 13, 15], ![0, 16, 17, 10, 14, 15]], [
      ⟨⟨![⟨9, 0⟩, ⟨5, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨33084, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 24444⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 37548⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 58500⟩⟩, [0, 1, 2, 3], [15]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 19⟩, ⟨0, 15⟩], ⟨0, 42210⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 5⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 30⟩], ⟨0, 56520⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨14, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨5, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨1932, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨0, 8⟩], ⟨0, 396⟩⟩, [4, 5, 6, 7], [15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩], ⟨4464, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨153, 0⟩, ⟨0, 328⟩, ⟨0, 120⟩, ⟨0, 832⟩, ⟨0, 39⟩], ⟨0, 670212⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 765⟩, ⟨1640, 0⟩, ⟨2992, 0⟩, ⟨1768, 0⟩, ⟨195, 0⟩], ⟨3351060, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨72, 0⟩, ⟨176, 0⟩, ⟨104, 0⟩, ⟨0, 13⟩], ⟨169812, 0⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨64, 0⟩, ⟨0, 40⟩, ⟨0, 104⟩, ⟨0, 13⟩], ⟨0, 29964⟩⟩, [8, 9, 10], [12, 13, 14]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 5232⟩⟩, [8, 9, 10, 11, 12, 13, 14], [15]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨63, 0⟩, ⟨0, 67⟩, ⟨0, 130⟩, ⟨0, 13⟩], ⟨0, 54936⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨0, 67⟩, ⟨0, 80⟩, ⟨0, 208⟩, ⟨0, 221⟩], ⟨0, 277548⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 102⟩, ⟨80, 0⟩, ⟨39, 0⟩, ⟨221, 0⟩], ⟨88944, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [4, 5, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [5, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9], [10, 7, 8, 8, 8, 8, 8, 8, 8, 9], [7, 8, 8, 8, 8, 8, 8, 8, 9], [8, 8, 8, 8, 8, 8, 8, 9], [11, 12, 13, 14, 14, 14, 15], [12, 13, 14, 14, 14, 15], [13, 14, 14, 14, 15], [16, 16, 16, 15], [17, 17, 15], [18, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0165 w150MassD6Chunk0165_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722005001921163633805385583317181891536702436498349388097021256494127678688627523584⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_misc : w150D6Packet0121Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_vertices01 : sliceAll w150D6Packet0121Packet.geometry.vertices (fastVertexTest w150D6Packet0121Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_vertices02 : sliceAll w150D6Packet0121Packet.geometry.vertices (fastVertexTest w150D6Packet0121Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_vertices03 : sliceAll w150D6Packet0121Packet.geometry.vertices (fastVertexTest w150D6Packet0121Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_vertices04 : sliceAll w150D6Packet0121Packet.geometry.vertices (fastVertexTest w150D6Packet0121Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_vertices05 : sliceAll w150D6Packet0121Packet.geometry.vertices (fastVertexTest w150D6Packet0121Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_vertices_all : sliceLedger w150D6Packet0121Packet.geometry.vertices (fastVertexTest w150D6Packet0121Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0121_vertices01, w150D6Packet0121_vertices02, w150D6Packet0121_vertices03, w150D6Packet0121_vertices04, w150D6Packet0121_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_vertices_all_standard : sliceLedger w150D6Packet0121Packet.geometry.vertices (w150D6Packet0121Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0121_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_planes01 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_planes02 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_planes03 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_planes04 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_planes05 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_planes06 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_planes07 : sliceAll w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 18 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_planes_all : sliceLedger w150D6Packet0121Packet.geometry.planes (fun G => G.check w150D6Packet0121Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0121_planes01, w150D6Packet0121_planes02, w150D6Packet0121_planes03, w150D6Packet0121_planes04, w150D6Packet0121_planes05, w150D6Packet0121_planes06, w150D6Packet0121_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_pairs01 : sliceAll (List.range w150D6Packet0121Packet.geometry.faces.length) w150D6Packet0121Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_pairs02 : sliceAll (List.range w150D6Packet0121Packet.geometry.faces.length) w150D6Packet0121Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_pairs03 : sliceAll (List.range w150D6Packet0121Packet.geometry.faces.length) w150D6Packet0121Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_pairs04 : sliceAll (List.range w150D6Packet0121Packet.geometry.faces.length) w150D6Packet0121Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_pairs_all : sliceLedger (List.range w150D6Packet0121Packet.geometry.faces.length) w150D6Packet0121Packet.pairTests 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0121_pairs01, w150D6Packet0121_pairs02, w150D6Packet0121_pairs03, w150D6Packet0121_pairs04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_volumes01 : sliceAll (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_volumes02 : sliceAll (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_volumes03 : sliceAll (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_volumes04 : sliceAll (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_volumes05 : sliceAll (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_volumes06 : sliceAll (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_volumes_all : sliceLedger (List.finRange w150D6Packet0121Packet.masses.length) (w150D6Packet0121Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0121_volumes01, w150D6Packet0121_volumes02, w150D6Packet0121_volumes03, w150D6Packet0121_volumes04, w150D6Packet0121_volumes05, w150D6Packet0121_volumes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0121 : List (ChamberPacket 5) := [w150D6Packet0121Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_checked : w150D6Packet0121.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0121_misc w150D6Packet0121_vertices_all_standard w150D6Packet0121_planes_all w150D6Packet0121_pairs_all w150D6Packet0121_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0121_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0121) 32651735040000000000000 1416999436200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0122 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2762, 3127, 3205, 3817, 3895, 4794], 6⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722005001921163640542081240990199428119101494173174082301974043023571706754927427584⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0122_fast : w150D6Packet0122.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0122_checked : w150D6Packet0122.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0122_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0122_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0122) 32651735040000000000000 108269038800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0123 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6533, 7126, 7831, 8707, 8953, 11250], 14⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 1, 2], ![0, 6, 7, 9, 8, 10], ![0, 6, 7, 9, 8, 2], ![0, 6, 11, 12, 8, 10], ![0, 6, 11, 9, 8, 10], ![0, 6, 11, 9, 8, 2], ![0, 13, 1, 2, 3, 4], ![0, 13, 7, 8, 1, 2], ![0, 13, 7, 9, 8, 10], ![0, 13, 7, 9, 8, 2], ![0, 13, 8, 1, 2, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 10860⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨34, 0⟩], ⟨73560, 0⟩⟩, [1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 50124⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨10860, 0⟩⟩, [2, 5, 9], [3, 6, 10]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 30⟩], ⟨0, 73560⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26544⟩⟩, [7], [11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34296, 0⟩⟩, [8, 9, 10], [11]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [2, 2, 3, 3, 3, 4, 4, 4, 4, 4], [5, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 4, 4, 4, 4, 4], [6, 6, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [7, 7, 7, 8], [2, 2, 9], [5, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0166 w150MassD6Chunk0166_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0167 w150MassD6Chunk0167_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722005001921163640542081240990199428119146095663571141012955914003658200484532977664⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0123_fast : w150D6Packet0123.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0123_checked : w150D6Packet0123.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0123_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0123_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0123) 32651735040000000000000 1689873759000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0124Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9856, 10899, 11163, 12821, 13115, 17746], 21⟩, [⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 2, 3, 6, 4, 5], ![0, 2, 3, 6, 7, 8], ![0, 2, 3, 6, 5, 8], ![0, 2, 3, 7, 9, 8], ![0, 2, 7, 10, 9, 8], ![0, 11, 7, 10, 9, 8], ![0, 11, 12, 10, 9, 8], ![0, 11, 12, 13, 9, 8], ![0, 11, 12, 13, 14, 8], ![0, 11, 12, 15, 13, 14], ![0, 11, 12, 15, 14, 16], ![0, 11, 17, 15, 13, 14], ![0, 11, 17, 15, 14, 16], ![0, 11, 17, 18, 15, 13], ![0, 19, 1, 2, 3, 5], ![0, 19, 12, 10, 9, 8], ![0, 19, 12, 13, 9, 8], ![0, 19, 12, 13, 14, 8], ![0, 19, 12, 15, 13, 14], ![0, 19, 12, 15, 14, 16], ![0, 19, 2, 10, 9, 8], ![0, 19, 2, 3, 5, 8], ![0, 19, 2, 3, 9, 8], ![0, 19, 13, 1, 3, 5], ![0, 19, 13, 3, 5, 8], ![0, 19, 13, 3, 9, 8], ![0, 19, 13, 1, 5, 8], ![0, 19, 13, 1, 14, 8]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨25758, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 20⟩, ⟨0, 1⟩, ⟨0, 20⟩, ⟨0, 1⟩], ⟨0, 24018⟩⟩, [0, 15], [6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 60180⟩⟩, [0], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 11400⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [1, 15, 24], [3, 21, 22, 23, 25, 26]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 39⟩, ⟨0, 13⟩, ⟨0, 64⟩, ⟨0, 64⟩], ⟨0, 137232⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 39⟩, ⟨0, 13⟩, ⟨0, 52⟩, ⟨0, 76⟩], ⟨0, 137232⟩⟩, [1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5148⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 29⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 52884⟩⟩, [1, 2, 3, 4, 5], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨10488, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨0, 16⟩], ⟨0, 45084⟩⟩, [6], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5148⟩⟩, [6], [12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨33, 0⟩, ⟨1, 0⟩, ⟨32, 0⟩, ⟨0, 0⟩], ⟨37284, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨2, 0⟩], ⟨0, 24996⟩⟩, [7, 16], [8, 9, 17, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 40⟩, ⟨0, 2⟩], ⟨0, 47580⟩⟩, [7, 16], [10, 11, 19, 20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 37284⟩⟩, [7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨0, 255⟩, ⟨0, 255⟩, ⟨0, 480⟩, ⟨0, 30⟩], ⟨0, 424932⟩⟩, [8, 17], [9, 18]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 2⟩], ⟨0, 39516⟩⟩, [8, 9, 17, 18], [10, 11, 19, 20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 39516⟩⟩, [10, 19], [11, 20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 17⟩], ⟨0, 2232⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 43668⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 32⟩, ⟨6, 0⟩], ⟨0, 17772⟩⟩, [15], [24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨39, 0⟩, ⟨3, 0⟩, ⟨40, 0⟩, ⟨2, 0⟩], ⟨47580, 0⟩⟩, [16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨33, 0⟩, ⟨1, 0⟩, ⟨32, 0⟩, ⟨2, 0⟩], ⟨39516, 0⟩⟩, [16, 17, 18, 19, 20], [24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨10488, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨3, 0⟩, ⟨0, 29⟩, ⟨0, 32⟩, ⟨6, 0⟩], ⟨0, 10476⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 10488⟩⟩, [22, 25], [23, 26]⟩,
      ⟨⟨![⟨425, 0⟩, ⟨0, 221⟩, ⟨0, 221⟩, ⟨0, 416⟩, ⟨0, 26⟩], ⟨0, 302124⟩⟩, [24], [27, 28]⟩,
      ⟨⟨![⟨697, 0⟩, ⟨51, 0⟩, ⟨0, 493⟩, ⟨0, 416⟩, ⟨0, 26⟩], ⟨0, 178092⟩⟩, [25, 26], [27, 28]⟩,
      ⟨⟨![⟨9775, 0⟩, ⟨0, 2907⟩, ⟨0, 7259⟩, ⟨0, 9568⟩, ⟨0, 598⟩], ⟨0, 6948852⟩⟩, [27], [28]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 13, 14, 14, 15, 15, 15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [16, 17, 17, 15, 15, 15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [17, 17, 15, 15, 15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [18, 15, 15, 15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [15, 15, 15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [19, 20, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [20, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [1, 1, 1, 1, 1, 4, 4, 4, 21, 21, 21, 21, 21], [13, 13, 14, 14, 22, 22, 22, 23, 23, 23, 23, 23], [16, 17, 17, 22, 22, 22, 23, 23, 23, 23, 23], [17, 17, 22, 22, 22, 23, 23, 23, 23, 23], [18, 22, 22, 22, 23, 23, 23, 23, 23], [22, 22, 22, 23, 23, 23, 23, 23], [24, 24, 25, 25, 25, 25, 25], [26, 25, 25, 25, 25, 25], [25, 25, 25, 25, 25], [4, 4, 27, 27], [26, 28, 28], [28, 28], [29], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0169 w150MassD6Chunk0169_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0169 w150MassD6Chunk0169_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0169 w150MassD6Chunk0169_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0169 w150MassD6Chunk0169_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0169 w150MassD6Chunk0169_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0170 w150MassD6Chunk0170_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0170 w150MassD6Chunk0170_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0170 w150MassD6Chunk0170_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0170 w150MassD6Chunk0170_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0170 w150MassD6Chunk0170_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0171 w150MassD6Chunk0171_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0171 w150MassD6Chunk0171_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0171 w150MassD6Chunk0171_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0171 w150MassD6Chunk0171_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0171 w150MassD6Chunk0171_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0172 w150MassD6Chunk0172_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0172 w150MassD6Chunk0172_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0172 w150MassD6Chunk0172_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0172 w150MassD6Chunk0172_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0172 w150MassD6Chunk0172_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640542081240990199428119146269888142355496341890398003639237816090624⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_misc : w150D6Packet0124Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_vertices01 : sliceAll w150D6Packet0124Packet.geometry.vertices (fastVertexTest w150D6Packet0124Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_vertices02 : sliceAll w150D6Packet0124Packet.geometry.vertices (fastVertexTest w150D6Packet0124Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_vertices03 : sliceAll w150D6Packet0124Packet.geometry.vertices (fastVertexTest w150D6Packet0124Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_vertices04 : sliceAll w150D6Packet0124Packet.geometry.vertices (fastVertexTest w150D6Packet0124Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_vertices05 : sliceAll w150D6Packet0124Packet.geometry.vertices (fastVertexTest w150D6Packet0124Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_vertices_all : sliceLedger w150D6Packet0124Packet.geometry.vertices (fastVertexTest w150D6Packet0124Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0124_vertices01, w150D6Packet0124_vertices02, w150D6Packet0124_vertices03, w150D6Packet0124_vertices04, w150D6Packet0124_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_vertices_all_standard : sliceLedger w150D6Packet0124Packet.geometry.vertices (w150D6Packet0124Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0124_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_planes01 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_planes02 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_planes03 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_planes04 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_planes05 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_planes06 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_planes07 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_planes08 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_planes09 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_planes10 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_planes_all : sliceLedger w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0124_planes01, w150D6Packet0124_planes02, w150D6Packet0124_planes03, w150D6Packet0124_planes04, w150D6Packet0124_planes05, w150D6Packet0124_planes06, w150D6Packet0124_planes07, w150D6Packet0124_planes08, w150D6Packet0124_planes09, w150D6Packet0124_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_pairs01 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_pairs02 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_pairs03 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_pairs04 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_pairs05 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_pairs06 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_pairs07 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_pairs08 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 28 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_pairs_all : sliceLedger (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0124_pairs01, w150D6Packet0124_pairs02, w150D6Packet0124_pairs03, w150D6Packet0124_pairs04, w150D6Packet0124_pairs05, w150D6Packet0124_pairs06, w150D6Packet0124_pairs07, w150D6Packet0124_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_volumes01 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_volumes02 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_volumes03 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_volumes04 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_volumes05 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_volumes06 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_volumes07 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_volumes08 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_volumes09 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_volumes10 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_volumes_all : sliceLedger (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0124_volumes01, w150D6Packet0124_volumes02, w150D6Packet0124_volumes03, w150D6Packet0124_volumes04, w150D6Packet0124_volumes05, w150D6Packet0124_volumes06, w150D6Packet0124_volumes07, w150D6Packet0124_volumes08, w150D6Packet0124_volumes09, w150D6Packet0124_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0124 : List (ChamberPacket 5) := [w150D6Packet0124Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_checked : w150D6Packet0124.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0124_misc w150D6Packet0124_vertices_all_standard w150D6Packet0124_planes_all w150D6Packet0124_pairs_all w150D6Packet0124_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0124_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0124) 32651735040000000000000 3593639252700 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0125 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5712, 6279, 6963, 7224, 7524, 9498], 12⟩, [⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 7, 9, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 10, 8, 7, 9, 5], ![0, 10, 8, 6, 7, 5], ![0, 10, 8, 6, 4, 5], ![0, 10, 11, 7, 9, 5]], [
      ⟨⟨![⟨15, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨37746, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨34, 0⟩], ⟨61344, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨34, 0⟩], ⟨46836, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 37746⟩⟩, [1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 61344⟩⟩, [3, 6], [4, 5, 7, 8]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩], ⟨46836, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [4, 4, 2, 2, 2, 2], [3, 2, 2, 2, 2], [2, 2, 2, 2], [4, 4, 5], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163633802094574202539479452392323908663472603669808368515080208647192576⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0125_fast : w150D6Packet0125.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0125_checked : w150D6Packet0125.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0125_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0125_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0125) 32651735040000000000000 182586943800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0126Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10205, 11342, 11825, 12322, 12658, 17248], 21⟩, [⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 558, 558, 564, 564, 900], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 3, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 7, 5], ![0, 10, 8, 6, 3, 5], ![0, 10, 8, 6, 7, 5], ![0, 10, 8, 9, 7, 5], ![0, 10, 11, 9, 7, 5], ![0, 10, 11, 12, 7, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 11, 14, 12, 13], ![0, 10, 11, 14, 13, 15], ![0, 10, 16, 8, 6, 3], ![0, 10, 17, 11, 14, 15], ![0, 18, 1, 2, 4, 5], ![0, 18, 1, 2, 7, 5], ![0, 18, 1, 9, 7, 5], ![0, 18, 19, 1, 2, 4], ![0, 18, 12, 2, 4, 5], ![0, 18, 12, 2, 7, 5], ![0, 18, 12, 19, 2, 4], ![0, 18, 12, 19, 4, 5], ![0, 18, 12, 19, 13, 5], ![0, 18, 11, 9, 7, 5], ![0, 18, 11, 12, 7, 5], ![0, 18, 11, 12, 13, 5], ![0, 18, 11, 14, 12, 13], ![0, 18, 11, 14, 13, 15], ![0, 17, 18, 11, 14, 15]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 45144⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 25⟩], ⟨0, 45144⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 21708⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 3, 4, 5], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 69300⟩⟩, [0, 1, 2, 3, 4, 5], [30]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 37746⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 37746⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 105⟩, ⟨0, 12⟩, ⟨0, 57⟩, ⟨0, 20⟩, ⟨0, 85⟩], ⟨0, 155682⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 33⟩], ⟨0, 51894⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 38⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 49104⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨8, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨37386, 0⟩⟩, [6, 7, 8], [14]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨10, 0⟩, ⟨0, 12⟩, ⟨5, 0⟩, ⟨0, 12⟩], ⟨0, 8928⟩⟩, [6, 7, 8], [15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨8220, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨15, 0⟩, ⟨0, 4⟩, ⟨15, 0⟩, ⟨0, 4⟩], ⟨10404, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [30]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 64⟩, ⟨0, 304⟩, ⟨0, 32⟩, ⟨17, 0⟩], ⟨0, 222084⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨145, 0⟩, ⟨0, 191⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 49104⟩⟩, [9], [12, 13]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨8, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨39618, 0⟩⟩, [9, 10, 11, 12, 13], [14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨30, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 17⟩], ⟨13392, 0⟩⟩, [9, 10, 11, 12, 13], [15]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 64⟩, ⟨0, 304⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 222084⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨8, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1116⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨16, 0⟩, ⟨0, 16⟩, ⟨15, 0⟩, ⟨0, 17⟩], ⟨0, 2232⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1674⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨12834, 0⟩⟩, [16, 20], [17, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨12834, 0⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [16, 17, 18, 20, 21], [19, 22]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 16⟩, ⟨0, 32⟩, ⟨0, 16⟩, ⟨3, 0⟩], ⟨0, 32748⟩⟩, [16, 17, 18], [20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 184⟩, ⟨50, 0⟩, ⟨0, 260⟩, ⟨0, 13⟩], ⟨0, 200016⟩⟩, [16, 17, 18], [25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 5232⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [30]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨3, 0⟩], ⟨0, 23820⟩⟩, [19], [20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 184⟩, ⟨63, 0⟩, ⟨0, 260⟩, ⟨0, 13⟩], ⟨0, 192762⟩⟩, [19], [25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 272⟩, ⟨0, 544⟩, ⟨0, 208⟩, ⟨0, 13⟩], ⟨0, 556716⟩⟩, [20, 21], [23, 24]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 144⟩, ⟨64, 0⟩, ⟨0, 208⟩, ⟨0, 13⟩], ⟨0, 146028⟩⟩, [20, 21, 22, 23, 24], [25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 272⟩, ⟨0, 272⟩, ⟨0, 208⟩, ⟨0, 13⟩], ⟨0, 404940⟩⟩, [22], [23, 24]⟩,
      ⟨⟨![⟨1173, 0⟩, ⟨0, 5168⟩, ⟨0, 7344⟩, ⟨0, 4784⟩, ⟨0, 299⟩], ⟨0, 9313620⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 176⟩, ⟨0, 176⟩, ⟨0, 208⟩, ⟨13, 0⟩], ⟨0, 285876⟩⟩, [25], [26, 27]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 260⟩, ⟨0, 13⟩], ⟨0, 200016⟩⟩, [25], [28, 29]⟩,
      ⟨⟨![⟨765, 0⟩, ⟨0, 2992⟩, ⟨0, 2992⟩, ⟨0, 3120⟩, ⟨0, 195⟩], ⟨0, 4859892⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 208⟩, ⟨0, 13⟩], ⟨0, 146028⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨0, 80⟩, ⟨0, 80⟩, ⟨0, 221⟩, ⟨0, 221⟩], ⟨0, 292056⟩⟩, [28], [29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [5, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [7, 8, 9, 9, 9, 9, 9, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [8, 9, 9, 9, 9, 9, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [9, 9, 9, 9, 9, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [14, 14, 15, 15, 16, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [18, 19, 19, 16, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [19, 19, 16, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [20, 16, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [16, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [21, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [22, 23, 24, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 27], [23, 24, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 27], [24, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 27], [28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 27], [22, 24, 30, 30, 31, 31, 31, 31, 31, 27], [24, 30, 30, 31, 31, 31, 31, 31, 27], [32, 32, 31, 31, 31, 31, 31, 27], [33, 31, 31, 31, 31, 31, 27], [31, 31, 31, 31, 31, 27], [34, 34, 35, 35, 27], [36, 37, 37, 27], [37, 37, 27], [38, 27], [27], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722005001921163633802094574202539479452392498133234687087055784762860518961930305536⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_misc : w150D6Packet0126Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_vertices01 : sliceAll w150D6Packet0126Packet.geometry.vertices (fastVertexTest w150D6Packet0126Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_vertices02 : sliceAll w150D6Packet0126Packet.geometry.vertices (fastVertexTest w150D6Packet0126Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_vertices03 : sliceAll w150D6Packet0126Packet.geometry.vertices (fastVertexTest w150D6Packet0126Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_vertices04 : sliceAll w150D6Packet0126Packet.geometry.vertices (fastVertexTest w150D6Packet0126Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_vertices05 : sliceAll w150D6Packet0126Packet.geometry.vertices (fastVertexTest w150D6Packet0126Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_vertices_all : sliceLedger w150D6Packet0126Packet.geometry.vertices (fastVertexTest w150D6Packet0126Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0126_vertices01, w150D6Packet0126_vertices02, w150D6Packet0126_vertices03, w150D6Packet0126_vertices04, w150D6Packet0126_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_vertices_all_standard : sliceLedger w150D6Packet0126Packet.geometry.vertices (w150D6Packet0126Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0126_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes01 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes02 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes03 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes04 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes05 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes06 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes07 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes08 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes09 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes10 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes11 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes12 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes13 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_planes_all : sliceLedger w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0126_planes01, w150D6Packet0126_planes02, w150D6Packet0126_planes03, w150D6Packet0126_planes04, w150D6Packet0126_planes05, w150D6Packet0126_planes06, w150D6Packet0126_planes07, w150D6Packet0126_planes08, w150D6Packet0126_planes09, w150D6Packet0126_planes10, w150D6Packet0126_planes11, w150D6Packet0126_planes12, w150D6Packet0126_planes13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_pairs01 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_pairs02 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_pairs03 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_pairs04 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_pairs05 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_pairs06 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_pairs07 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_pairs08 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 28 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_pairs_all : sliceLedger (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0126_pairs01, w150D6Packet0126_pairs02, w150D6Packet0126_pairs03, w150D6Packet0126_pairs04, w150D6Packet0126_pairs05, w150D6Packet0126_pairs06, w150D6Packet0126_pairs07, w150D6Packet0126_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volumes01 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volumes02 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volumes03 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volumes04 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volumes05 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volumes06 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volumes07 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volumes08 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volumes09 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volumes10 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volumes11 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volumes_all : sliceLedger (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0126_volumes01, w150D6Packet0126_volumes02, w150D6Packet0126_volumes03, w150D6Packet0126_volumes04, w150D6Packet0126_volumes05, w150D6Packet0126_volumes06, w150D6Packet0126_volumes07, w150D6Packet0126_volumes08, w150D6Packet0126_volumes09, w150D6Packet0126_volumes10, w150D6Packet0126_volumes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0126 : List (ChamberPacket 5) := [w150D6Packet0126Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_checked : w150D6Packet0126.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0126_misc w150D6Packet0126_vertices_all_standard w150D6Packet0126_planes_all w150D6Packet0126_pairs_all w150D6Packet0126_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0126_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0126) 32651735040000000000000 2061511762500 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0127 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4626, 5373, 5841, 5928, 6318, 7914], 10⟩, [⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 600, 600, 600, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 34⟩], ⟨0, 46836⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 34⟩], ⟨0, 46836⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 26⟩, ⟨0, 34⟩], ⟨0, 80316⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 42210⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨13, by decide⟩],
    161390602950985728260060282036213558722005001921163418122521236997421122116271627751618083506514428043935231379765198848⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0127_fast : w150D6Packet0127.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0127_checked : w150D6Packet0127.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0127_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0127_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0127) 32651735040000000000000 131429077200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0128Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10006, 11650, 12004, 12121, 12641, 17178], 21⟩, [⟨![912, 1179, 1179, 1179, 1179, 1572], 2⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 600, 600, 600, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 561, 561, 561, 561, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 564, 564, 900], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 566, 566, 566, 660, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 10, 11, 12, 13], ![0, 14, 1, 3, 4, 5], ![0, 14, 1, 3, 6, 5], ![0, 14, 1, 8, 6, 5], ![0, 14, 15, 1, 3, 6], ![0, 14, 15, 1, 8, 6], ![0, 14, 15, 16, 1, 8], ![0, 14, 10, 1, 8, 5], ![0, 14, 10, 1, 4, 5], ![0, 14, 10, 17, 8, 5], ![0, 14, 10, 12, 1, 8], ![0, 14, 10, 12, 17, 8], ![0, 14, 10, 12, 13, 1], ![0, 14, 10, 11, 12, 13], ![0, 18, 8, 7, 6, 5], ![0, 18, 19, 14, 15, 16], ![0, 18, 14, 8, 6, 5], ![0, 18, 14, 17, 8, 5], ![0, 18, 14, 15, 8, 6], ![0, 18, 14, 15, 16, 8]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨42210, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨26, 0⟩, ⟨34, 0⟩], ⟨80316, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 34⟩, ⟨0, 26⟩], ⟨0, 61164⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 97⟩, ⟨0, 97⟩, ⟨0, 97⟩], ⟨0, 193500⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 18], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 26⟩], ⟨0, 61164⟩⟩, [0, 1, 2, 3], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨14292, 0⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨123, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨123, 0⟩], ⟨211716, 0⟩⟩, [4], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨105, 0⟩, ⟨95, 0⟩, ⟨75, 0⟩, ⟨71, 0⟩, ⟨99, 0⟩], ⟨248310, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨42, 0⟩], ⟨99324, 0⟩⟩, [5, 6, 8], [7, 9]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨49662, 0⟩⟩, [5, 6, 7, 20], [8, 9, 10, 22, 23]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 17⟩, ⟨0, 51⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 99324⟩⟩, [5, 6, 7, 20], [11, 12, 13, 14, 15, 16, 21]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 72⟩, ⟨0, 72⟩], ⟨0, 99324⟩⟩, [5, 6, 7], [17]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨99324, 0⟩⟩, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨99324, 0⟩⟩, [8, 9, 22], [10, 23]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 49662⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 49662⟩⟩, [8, 9, 10], [17]⟩,
      ⟨⟨![⟨210, 0⟩, ⟨0, 1445⟩, ⟨1785, 0⟩, ⟨578, 0⟩, ⟨0, 238⟩], ⟨496620, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 210⟩, ⟨1445, 0⟩, ⟨0, 459⟩, ⟨0, 1904⟩, ⟨238, 0⟩], ⟨0, 496620⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨289, 0⟩, ⟨0, 357⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 99324⟩⟩, [11, 12], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨289, 0⟩, ⟨289, 0⟩, ⟨0, 357⟩, ⟨0, 357⟩], ⟨0, 99324⟩⟩, [11, 12, 13, 14, 15, 16], [17]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨289, 0⟩, ⟨0, 383⟩, ⟨0, 0⟩, ⟨0, 42⟩], ⟨0, 99324⟩⟩, [13], [14, 15, 16]⟩,
      ⟨⟨![⟨168, 0⟩, ⟨0, 1156⟩, ⟨5627, 0⟩, ⟨0, 5355⟩, ⟨1428, 0⟩], ⟨397296, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨289, 0⟩, ⟨0, 357⟩, ⟨289, 0⟩, ⟨0, 357⟩], ⟨0, 99324⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨289, 0⟩, ⟨0, 383⟩, ⟨315, 0⟩, ⟨0, 357⟩], ⟨0, 99324⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 30⟩], ⟨0, 61164⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 34⟩], ⟨0, 99324⟩⟩, [19], [20, 21, 22, 23]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨49662, 0⟩⟩, [21], [22, 23]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [8, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 13, 13, 13, 13, 13, 13], [9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 13, 13, 13, 13, 13, 13], [10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 13, 13, 13, 13, 13, 13], [9, 14, 15, 15, 15, 15, 15, 15, 16, 13, 13, 13, 13, 13, 13], [14, 15, 15, 15, 15, 15, 15, 16, 13, 13, 13, 13, 13, 13], [15, 15, 15, 15, 15, 15, 16, 13, 13, 13, 13, 13, 13], [17, 18, 19, 19, 19, 20, 13, 13, 13, 13, 13, 13], [18, 19, 19, 19, 20, 13, 13, 13, 13, 13, 13], [21, 21, 21, 20, 13, 13, 13, 13, 13, 13], [22, 23, 20, 13, 13, 13, 13, 13, 13], [24, 20, 13, 13, 13, 13, 13, 13], [20, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [25, 4, 4, 4, 4], [26, 26, 26, 26], [11, 10, 10], [27, 27], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722005001921163418122521236997421122116271801976189297989900404438280670133048311808⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_misc : w150D6Packet0128Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_vertices01 : sliceAll w150D6Packet0128Packet.geometry.vertices (fastVertexTest w150D6Packet0128Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_vertices02 : sliceAll w150D6Packet0128Packet.geometry.vertices (fastVertexTest w150D6Packet0128Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_vertices03 : sliceAll w150D6Packet0128Packet.geometry.vertices (fastVertexTest w150D6Packet0128Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_vertices04 : sliceAll w150D6Packet0128Packet.geometry.vertices (fastVertexTest w150D6Packet0128Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_vertices05 : sliceAll w150D6Packet0128Packet.geometry.vertices (fastVertexTest w150D6Packet0128Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_vertices_all : sliceLedger w150D6Packet0128Packet.geometry.vertices (fastVertexTest w150D6Packet0128Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0128_vertices01, w150D6Packet0128_vertices02, w150D6Packet0128_vertices03, w150D6Packet0128_vertices04, w150D6Packet0128_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_vertices_all_standard : sliceLedger w150D6Packet0128Packet.geometry.vertices (w150D6Packet0128Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0128_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_planes01 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_planes02 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_planes03 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_planes04 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_planes05 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_planes06 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_planes07 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_planes08 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_planes09 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_planes10 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 27 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_planes_all : sliceLedger w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0128_planes01, w150D6Packet0128_planes02, w150D6Packet0128_planes03, w150D6Packet0128_planes04, w150D6Packet0128_planes05, w150D6Packet0128_planes06, w150D6Packet0128_planes07, w150D6Packet0128_planes08, w150D6Packet0128_planes09, w150D6Packet0128_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_pairs01 : sliceAll (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_pairs02 : sliceAll (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_pairs03 : sliceAll (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_pairs04 : sliceAll (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_pairs05 : sliceAll (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_pairs06 : sliceAll (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_pairs_all : sliceLedger (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0128_pairs01, w150D6Packet0128_pairs02, w150D6Packet0128_pairs03, w150D6Packet0128_pairs04, w150D6Packet0128_pairs05, w150D6Packet0128_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_volumes01 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_volumes02 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_volumes03 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_volumes04 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_volumes05 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_volumes06 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_volumes07 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_volumes08 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_volumes_all : sliceLedger (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0128_volumes01, w150D6Packet0128_volumes02, w150D6Packet0128_volumes03, w150D6Packet0128_volumes04, w150D6Packet0128_volumes05, w150D6Packet0128_volumes06, w150D6Packet0128_volumes07, w150D6Packet0128_volumes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0128 : List (ChamberPacket 5) := [w150D6Packet0128Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_checked : w150D6Packet0128.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0128_misc w150D6Packet0128_vertices_all_standard w150D6Packet0128_planes_all w150D6Packet0128_pairs_all w150D6Packet0128_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0128_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0128) 32651735040000000000000 1607366025000 = true := by decide +kernel

end Goldbach.DS7.Finite

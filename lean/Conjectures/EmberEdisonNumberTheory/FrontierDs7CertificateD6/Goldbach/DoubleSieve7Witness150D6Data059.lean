import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data027

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data059 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0205Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9132, 9696, 10536, 11460, 11952, 12024], 18⟩, [⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 12, 4, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 14, 6, 7, 5], ![0, 10, 14, 6, 4, 5], ![0, 10, 14, 12, 4, 5], ![0, 10, 14, 12, 13, 5], ![0, 10, 14, 15, 7, 5], ![0, 10, 14, 15, 13, 5], ![0, 16, 8, 9, 7, 5], ![0, 16, 8, 6, 7, 5], ![0, 16, 8, 6, 4, 5], ![0, 16, 14, 6, 7, 5], ![0, 16, 14, 6, 4, 5], ![0, 16, 14, 12, 4, 5], ![0, 16, 14, 12, 13, 5], ![0, 16, 14, 15, 7, 5], ![0, 16, 14, 15, 13, 5], ![0, 16, 17, 9, 7, 5], ![0, 16, 17, 15, 7, 5], ![0, 16, 17, 15, 13, 5]], [
      ⟨⟨![⟨10, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩, ⟨24, 0⟩], ⟨40968, 0⟩⟩, [0, 6], [1, 2, 7, 8]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩, ⟨10, 0⟩], ⟨31728, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 18, 19, 20, 27], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 28, 29]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨18840, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 12⟩], ⟨0, 20484⟩⟩, [1, 4, 7, 12, 19, 21], [2, 5, 8, 13, 20, 22]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 5⟩], ⟨0, 15864⟩⟩, [3, 18], [4, 5, 19, 20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [6, 7, 8, 12, 13, 16, 21, 22, 25, 28], [9, 10, 11, 14, 15, 17, 23, 24, 26, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 25056⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨27672, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨36252, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7812⟩⟩, [10, 14, 23], [11, 15, 24]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 12528⟩⟩, [12, 13, 21, 22], [16, 17, 25, 26]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨10, 0⟩, ⟨8, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨36252, 0⟩⟩, [14, 15, 23, 24], [16, 17, 25, 26]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨18840, 0⟩⟩, [18, 19, 20], [27, 28, 29]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨10, 0⟩, ⟨8, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨27672, 0⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [4, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [4, 6, 6, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 6, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 5, 2, 2, 2, 2, 2, 2, 14, 14, 14], [4, 2, 2, 2, 2, 2, 2, 14, 14, 14], [2, 2, 2, 2, 2, 2, 14, 14, 14], [4, 6, 6, 12, 12, 15, 15, 15], [6, 6, 12, 12, 15, 15, 15], [11, 13, 13, 15, 15, 15], [13, 13, 15, 15, 15], [6, 15, 15, 15], [15, 15, 15], [2, 2], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0270 w150MassD6Chunk0270_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0271 w150MassD6Chunk0271_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901349404544622273694119694611724434255899309695698500296373837057447148035018881761280⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_misc : w150D6Packet0205Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_vertices01 : sliceAll w150D6Packet0205Packet.geometry.vertices (fastVertexTest w150D6Packet0205Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_vertices02 : sliceAll w150D6Packet0205Packet.geometry.vertices (fastVertexTest w150D6Packet0205Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_vertices03 : sliceAll w150D6Packet0205Packet.geometry.vertices (fastVertexTest w150D6Packet0205Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_vertices04 : sliceAll w150D6Packet0205Packet.geometry.vertices (fastVertexTest w150D6Packet0205Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_vertices05 : sliceAll w150D6Packet0205Packet.geometry.vertices (fastVertexTest w150D6Packet0205Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_vertices_all : sliceLedger w150D6Packet0205Packet.geometry.vertices (fastVertexTest w150D6Packet0205Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0205_vertices01, w150D6Packet0205_vertices02, w150D6Packet0205_vertices03, w150D6Packet0205_vertices04, w150D6Packet0205_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_vertices_all_standard : sliceLedger w150D6Packet0205Packet.geometry.vertices (w150D6Packet0205Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0205_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_planes01 : sliceAll w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_planes02 : sliceAll w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_planes03 : sliceAll w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_planes04 : sliceAll w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_planes05 : sliceAll w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_planes06 : sliceAll w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_planes_all : sliceLedger w150D6Packet0205Packet.geometry.planes (fun G => G.check w150D6Packet0205Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0205_planes01, w150D6Packet0205_planes02, w150D6Packet0205_planes03, w150D6Packet0205_planes04, w150D6Packet0205_planes05, w150D6Packet0205_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_pairs01 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_pairs02 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_pairs03 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_pairs04 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_pairs05 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_pairs06 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_pairs07 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_pairs08 : sliceAll (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_pairs_all : sliceLedger (List.range w150D6Packet0205Packet.geometry.faces.length) w150D6Packet0205Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0205_pairs01, w150D6Packet0205_pairs02, w150D6Packet0205_pairs03, w150D6Packet0205_pairs04, w150D6Packet0205_pairs05, w150D6Packet0205_pairs06, w150D6Packet0205_pairs07, w150D6Packet0205_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_volumes01 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_volumes02 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_volumes03 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_volumes04 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_volumes05 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_volumes06 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_volumes07 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_volumes08 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_volumes09 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_volumes10 : sliceAll (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_volumes_all : sliceLedger (List.finRange w150D6Packet0205Packet.masses.length) (w150D6Packet0205Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0205_volumes01, w150D6Packet0205_volumes02, w150D6Packet0205_volumes03, w150D6Packet0205_volumes04, w150D6Packet0205_volumes05, w150D6Packet0205_volumes06, w150D6Packet0205_volumes07, w150D6Packet0205_volumes08, w150D6Packet0205_volumes09, w150D6Packet0205_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0205 : List (ChamberPacket 5) := [w150D6Packet0205Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_checked : w150D6Packet0205.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0205_misc w150D6Packet0205_vertices_all_standard w150D6Packet0205_planes_all w150D6Packet0205_pairs_all w150D6Packet0205_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0205_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0205) 32651735040000000000000 150465600000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0206 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4212, 4464, 5868, 5904, 5952, 6000], 9⟩, [⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 8, 1, 2, 4, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901349404544622270243246521203888337064825727378698742367778759978199026273230784561152⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0206_fast : w150D6Packet0206.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0206_checked : w150D6Packet0206.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0206_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0206_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0206) 32651735040000000000000 1679616000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0207Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9168, 9528, 11016, 11112, 11952, 12024], 18⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 8, 1, 2, 3, 4], ![0, 8, 1, 2, 7, 3], ![0, 8, 9, 1, 3, 4], ![0, 10, 11, 9, 3, 4], ![0, 10, 11, 12, 13, 4], ![0, 10, 11, 12, 9, 4], ![0, 10, 8, 11, 12, 9], ![0, 10, 8, 11, 9, 3], ![0, 10, 8, 14, 11, 12], ![0, 10, 8, 14, 15, 12], ![0, 10, 8, 14, 7, 3], ![0, 10, 8, 14, 11, 3], ![0, 10, 8, 2, 3, 4], ![0, 10, 8, 2, 7, 3], ![0, 10, 8, 9, 3, 4], ![0, 16, 1, 2, 4, 5], ![0, 16, 17, 2, 4, 5], ![0, 16, 17, 10, 2, 4], ![0, 16, 17, 10, 13, 4], ![0, 16, 8, 1, 2, 4], ![0, 16, 8, 9, 1, 4], ![0, 16, 10, 12, 13, 4], ![0, 16, 10, 12, 9, 4], ![0, 16, 10, 8, 2, 4], ![0, 16, 10, 8, 9, 4], ![0, 16, 10, 8, 12, 9], ![0, 16, 10, 8, 15, 12]], [
      ⟨⟨![⟨18, 0⟩, ⟨22, 0⟩, ⟨31, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩], ⟨59904, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [0, 1, 6, 7, 8, 24, 25], [2, 9, 10, 11, 12, 13, 14, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 17460⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 9⟩], ⟨0, 29952⟩⟩, [0, 1, 2], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨39, 0⟩, ⟨17, 0⟩, ⟨26, 0⟩], ⟨78768, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 31968⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 26040⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 39384⟩⟩, [3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 12⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 12⟩], ⟨0, 50952⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨13, 0⟩, ⟨41, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩], ⟨57288, 0⟩⟩, [6, 7, 8], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨12, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩], ⟨60192, 0⟩⟩, [7, 24], [8, 25]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 15072⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨16, 0⟩, ⟨30, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨71856, 0⟩⟩, [9, 10, 28], [11, 12, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [9, 10, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 24⟩, ⟨0, 43⟩], ⟨0, 74760⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩], ⟨11016, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 11016⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨30, 0⟩], ⟨22032, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 13⟩, ⟨0, 41⟩, ⟨0, 4⟩, ⟨15, 0⟩], ⟨0, 38808⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 24⟩], ⟨0, 39852⟩⟩, [18], [19, 20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [18, 19, 20, 21], [22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨6, 0⟩], ⟨30888, 0⟩⟩, [18], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨16740, 0⟩⟩, [19], [20, 21]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨28, 0⟩], ⟨49284, 0⟩⟩, [19, 20, 21], [22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨21456, 0⟩⟩, [22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨12, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 5832⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨16, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩, ⟨30, 0⟩], ⟨71856, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨29, 0⟩, ⟨30, 0⟩], ⟨71856, 0⟩⟩, [26, 27], [28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 1, 1, 1, 1, 1, 1, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 1, 1, 1, 1, 1, 1, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [1, 1, 1, 1, 1, 1, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 14, 14, 15, 15, 16, 16, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [14, 14, 15, 15, 16, 16, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [17, 18, 18, 16, 16, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [18, 18, 16, 16, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [19, 16, 16, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [16, 16, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [15, 20, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [20, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [21, 21, 21, 22, 22, 23, 23, 23, 23, 23, 23], [24, 24, 25, 25, 22, 22, 22, 22, 22, 22], [26, 25, 25, 22, 22, 22, 22, 22, 22], [25, 25, 22, 22, 22, 22, 22, 22], [27, 28, 28, 28, 28, 28, 28], [28, 28, 28, 28, 28, 28], [12, 29, 29, 1, 1], [29, 29, 1, 1], [30, 31, 31], [31, 31], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901349404544622270243246521216442540535599088906370321214194092810403728154959598845952⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_misc : w150D6Packet0207Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_vertices01 : sliceAll w150D6Packet0207Packet.geometry.vertices (fastVertexTest w150D6Packet0207Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_vertices02 : sliceAll w150D6Packet0207Packet.geometry.vertices (fastVertexTest w150D6Packet0207Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_vertices03 : sliceAll w150D6Packet0207Packet.geometry.vertices (fastVertexTest w150D6Packet0207Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_vertices04 : sliceAll w150D6Packet0207Packet.geometry.vertices (fastVertexTest w150D6Packet0207Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_vertices05 : sliceAll w150D6Packet0207Packet.geometry.vertices (fastVertexTest w150D6Packet0207Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_vertices_all : sliceLedger w150D6Packet0207Packet.geometry.vertices (fastVertexTest w150D6Packet0207Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0207_vertices01, w150D6Packet0207_vertices02, w150D6Packet0207_vertices03, w150D6Packet0207_vertices04, w150D6Packet0207_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_vertices_all_standard : sliceLedger w150D6Packet0207Packet.geometry.vertices (w150D6Packet0207Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0207_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_planes01 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_planes02 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_planes03 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_planes04 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_planes05 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_planes06 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_planes07 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_planes08 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_planes09 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_planes10 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_planes11 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 30 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_planes_all : sliceLedger w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0207_planes01, w150D6Packet0207_planes02, w150D6Packet0207_planes03, w150D6Packet0207_planes04, w150D6Packet0207_planes05, w150D6Packet0207_planes06, w150D6Packet0207_planes07, w150D6Packet0207_planes08, w150D6Packet0207_planes09, w150D6Packet0207_planes10, w150D6Packet0207_planes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_pairs01 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_pairs02 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_pairs03 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_pairs04 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_pairs05 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_pairs06 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_pairs07 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_pairs08 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_pairs_all : sliceLedger (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0207_pairs01, w150D6Packet0207_pairs02, w150D6Packet0207_pairs03, w150D6Packet0207_pairs04, w150D6Packet0207_pairs05, w150D6Packet0207_pairs06, w150D6Packet0207_pairs07, w150D6Packet0207_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_volumes01 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_volumes02 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_volumes03 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_volumes04 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_volumes05 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_volumes06 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_volumes07 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_volumes08 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_volumes09 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_volumes10 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_volumes_all : sliceLedger (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0207_volumes01, w150D6Packet0207_volumes02, w150D6Packet0207_volumes03, w150D6Packet0207_volumes04, w150D6Packet0207_volumes05, w150D6Packet0207_volumes06, w150D6Packet0207_volumes07, w150D6Packet0207_volumes08, w150D6Packet0207_volumes09, w150D6Packet0207_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0207 : List (ChamberPacket 5) := [w150D6Packet0207Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_checked : w150D6Packet0207.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0207_misc w150D6Packet0207_vertices_all_standard w150D6Packet0207_planes_all w150D6Packet0207_pairs_all w150D6Packet0207_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0207_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0207) 32651735040000000000000 39582950400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0208Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8214, 8382, 9762, 9930, 10608, 10704], 16⟩, [⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 6, 5, 7], ![0, 8, 9, 10, 11, 12], ![0, 8, 6, 10, 11, 12], ![0, 8, 6, 5, 11, 12], ![0, 8, 6, 5, 7, 12], ![0, 13, 14, 15, 4, 5], ![0, 13, 14, 15, 5, 11], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 6, 5, 11], ![0, 13, 14, 6, 10, 11], ![0, 13, 6, 10, 11, 12], ![0, 13, 6, 5, 11, 12], ![0, 13, 6, 5, 7, 12], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 6, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 8, 9, 10, 17], [1, 11, 12, 13, 18]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 8, 9, 10, 11, 12, 13, 17, 18], [2, 14, 15, 16, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨22284, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨12, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩], ⟨16836, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2916, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨1, 0⟩], ⟨1464, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 7776⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨7, 0⟩], ⟨13260, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 14⟩], ⟨0, 9420⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 14⟩, ⟨0, 27⟩], ⟨0, 47484⟩⟩, [8, 9, 10, 11, 12, 13], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨28, 0⟩], ⟨33660, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨15180, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 11⟩], ⟨0, 33528⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨18540, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 25⟩], ⟨0, 42768⟩⟩, [15], [16]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 10, 0, 0, 1, 1, 1, 11, 11, 11], [10, 10, 0, 0, 1, 1, 1, 11, 11, 11], [0, 12, 12, 1, 1, 1, 11, 11, 11], [12, 12, 1, 1, 1, 11, 11, 11], [13, 1, 1, 1, 11, 11, 11], [1, 1, 1, 11, 11, 11], [14, 14, 15, 15, 15], [16, 15, 15, 15], [15, 15, 15], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨9, by decide⟩],
    161390602950985728260060282036149901349404544622270243246521216442540538522092181032127050601423790210066526137873334272⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_misc : w150D6Packet0208Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_vertices01 : sliceAll w150D6Packet0208Packet.geometry.vertices (fastVertexTest w150D6Packet0208Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_vertices02 : sliceAll w150D6Packet0208Packet.geometry.vertices (fastVertexTest w150D6Packet0208Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_vertices03 : sliceAll w150D6Packet0208Packet.geometry.vertices (fastVertexTest w150D6Packet0208Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_vertices04 : sliceAll w150D6Packet0208Packet.geometry.vertices (fastVertexTest w150D6Packet0208Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_vertices_all : sliceLedger w150D6Packet0208Packet.geometry.vertices (fastVertexTest w150D6Packet0208Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0208_vertices01, w150D6Packet0208_vertices02, w150D6Packet0208_vertices03, w150D6Packet0208_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_vertices_all_standard : sliceLedger w150D6Packet0208Packet.geometry.vertices (w150D6Packet0208Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0208_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_planes01 : sliceAll w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_planes02 : sliceAll w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_planes03 : sliceAll w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_planes04 : sliceAll w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_planes05 : sliceAll w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_planes06 : sliceAll w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 15 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_planes_all : sliceLedger w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0208_planes01, w150D6Packet0208_planes02, w150D6Packet0208_planes03, w150D6Packet0208_planes04, w150D6Packet0208_planes05, w150D6Packet0208_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_pairs01 : sliceAll (List.range w150D6Packet0208Packet.geometry.faces.length) w150D6Packet0208Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_pairs02 : sliceAll (List.range w150D6Packet0208Packet.geometry.faces.length) w150D6Packet0208Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_pairs03 : sliceAll (List.range w150D6Packet0208Packet.geometry.faces.length) w150D6Packet0208Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_pairs04 : sliceAll (List.range w150D6Packet0208Packet.geometry.faces.length) w150D6Packet0208Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_pairs05 : sliceAll (List.range w150D6Packet0208Packet.geometry.faces.length) w150D6Packet0208Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_pairs_all : sliceLedger (List.range w150D6Packet0208Packet.geometry.faces.length) w150D6Packet0208Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0208_pairs01, w150D6Packet0208_pairs02, w150D6Packet0208_pairs03, w150D6Packet0208_pairs04, w150D6Packet0208_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_volumes01 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_volumes02 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_volumes03 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_volumes04 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_volumes05 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_volumes06 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_volumes07 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_volumes_all : sliceLedger (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0208_volumes01, w150D6Packet0208_volumes02, w150D6Packet0208_volumes03, w150D6Packet0208_volumes04, w150D6Packet0208_volumes05, w150D6Packet0208_volumes06, w150D6Packet0208_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0208 : List (ChamberPacket 5) := [w150D6Packet0208Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_checked : w150D6Packet0208.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0208_misc w150D6Packet0208_vertices_all_standard w150D6Packet0208_planes_all w150D6Packet0208_pairs_all w150D6Packet0208_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0208_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0208) 32651735040000000000000 18307814400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0209Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9330, 9426, 10854, 11214, 11952, 12024], 18⟩, [⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 9, 5, 10], ![0, 1, 8, 4, 5, 10], ![0, 1, 8, 4, 11, 10], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 4, 11, 10], ![0, 1, 3, 12, 11, 10], ![0, 13, 14, 9, 7, 5], ![0, 13, 14, 9, 5, 10], ![0, 13, 14, 15, 9, 10], ![0, 13, 8, 6, 4, 5], ![0, 13, 8, 6, 7, 5], ![0, 13, 8, 9, 7, 5], ![0, 13, 8, 9, 5, 10], ![0, 13, 8, 4, 5, 10], ![0, 13, 8, 4, 11, 10], ![0, 13, 16, 8, 9, 10], ![0, 13, 16, 8, 11, 10], ![0, 13, 16, 15, 9, 10], ![0, 17, 1, 8, 9, 10], ![0, 17, 1, 8, 11, 10], ![0, 17, 1, 12, 11, 10], ![0, 17, 16, 8, 9, 10], ![0, 17, 16, 8, 11, 10], ![0, 17, 16, 15, 9, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2940⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 28⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 54960⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨18840, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3600⟩⟩, [1, 3, 15], [2, 4, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 28⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 43⟩], ⟨0, 74760⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨32, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨33240, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2940, 0⟩⟩, [3, 4, 5, 6, 7, 8, 24, 25], [9, 10, 11, 26]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨18840, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [5, 6, 17, 18, 21, 24, 27], [7, 8, 19, 20, 22, 25, 28]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨56, 0⟩, ⟨28, 0⟩, ⟨41, 0⟩, ⟨65, 0⟩], ⟨119640, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨22, 0⟩, ⟨11, 0⟩, ⟨24, 0⟩, ⟨48, 0⟩], ⟨69660, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨22, 0⟩, ⟨11, 0⟩, ⟨24, 0⟩, ⟨20, 0⟩], ⟨51180, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨36252, 0⟩⟩, [12, 13, 14], [21, 22, 23]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨27672, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 31⟩, ⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 71856⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 25056⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 25056⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨11, 0⟩, ⟨0, 3⟩, ⟨12, 0⟩, ⟨24, 0⟩], ⟨25344, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [21, 22, 27, 28], [23, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [11, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [12, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [14, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18], [15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18], [16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18], [5, 19, 19, 20, 20, 21, 21, 21, 18, 18, 18, 18, 18, 18], [19, 19, 20, 20, 21, 21, 21, 18, 18, 18, 18, 18, 18], [22, 10, 10, 21, 21, 21, 18, 18, 18, 18, 18, 18], [10, 10, 21, 21, 21, 18, 18, 18, 18, 18, 18], [23, 21, 21, 21, 18, 18, 18, 18, 18, 18], [21, 21, 21, 18, 18, 18, 18, 18, 18], [10, 24, 18, 18, 18, 18, 18, 18], [24, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18], [10, 8, 3, 3, 3], [8, 3, 3, 3], [3, 3, 3], [10, 24], [24], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0277 w150MassD6Chunk0277_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0278 w150MassD6Chunk0278_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901349404544622270243246521216442540538521378557185774070819350972253870453756769861632⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_misc : w150D6Packet0209Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_vertices01 : sliceAll w150D6Packet0209Packet.geometry.vertices (fastVertexTest w150D6Packet0209Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_vertices02 : sliceAll w150D6Packet0209Packet.geometry.vertices (fastVertexTest w150D6Packet0209Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_vertices03 : sliceAll w150D6Packet0209Packet.geometry.vertices (fastVertexTest w150D6Packet0209Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_vertices04 : sliceAll w150D6Packet0209Packet.geometry.vertices (fastVertexTest w150D6Packet0209Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_vertices05 : sliceAll w150D6Packet0209Packet.geometry.vertices (fastVertexTest w150D6Packet0209Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_vertices_all : sliceLedger w150D6Packet0209Packet.geometry.vertices (fastVertexTest w150D6Packet0209Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0209_vertices01, w150D6Packet0209_vertices02, w150D6Packet0209_vertices03, w150D6Packet0209_vertices04, w150D6Packet0209_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_vertices_all_standard : sliceLedger w150D6Packet0209Packet.geometry.vertices (w150D6Packet0209Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0209_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_planes01 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_planes02 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_planes03 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_planes04 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_planes05 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_planes06 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_planes07 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_planes08 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_planes09 : sliceAll w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_planes_all : sliceLedger w150D6Packet0209Packet.geometry.planes (fun G => G.check w150D6Packet0209Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0209_planes01, w150D6Packet0209_planes02, w150D6Packet0209_planes03, w150D6Packet0209_planes04, w150D6Packet0209_planes05, w150D6Packet0209_planes06, w150D6Packet0209_planes07, w150D6Packet0209_planes08, w150D6Packet0209_planes09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_pairs01 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_pairs02 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_pairs03 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_pairs04 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_pairs05 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_pairs06 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_pairs07 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_pairs08 : sliceAll (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_pairs_all : sliceLedger (List.range w150D6Packet0209Packet.geometry.faces.length) w150D6Packet0209Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0209_pairs01, w150D6Packet0209_pairs02, w150D6Packet0209_pairs03, w150D6Packet0209_pairs04, w150D6Packet0209_pairs05, w150D6Packet0209_pairs06, w150D6Packet0209_pairs07, w150D6Packet0209_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_volumes01 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_volumes02 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_volumes03 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_volumes04 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_volumes05 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_volumes06 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_volumes07 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_volumes08 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_volumes09 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_volumes10 : sliceAll (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_volumes_all : sliceLedger (List.finRange w150D6Packet0209Packet.masses.length) (w150D6Packet0209Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0209_volumes01, w150D6Packet0209_volumes02, w150D6Packet0209_volumes03, w150D6Packet0209_volumes04, w150D6Packet0209_volumes05, w150D6Packet0209_volumes06, w150D6Packet0209_volumes07, w150D6Packet0209_volumes08, w150D6Packet0209_volumes09, w150D6Packet0209_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0209 : List (ChamberPacket 5) := [w150D6Packet0209Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_checked : w150D6Packet0209.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0209_misc w150D6Packet0209_vertices_all_standard w150D6Packet0209_planes_all w150D6Packet0209_pairs_all w150D6Packet0209_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0209_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0209) 32651735040000000000000 37455436800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0210 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5154, 5178, 6162, 6186, 6624, 6696], 10⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![558, 558, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 4], ![0, 6, 7, 8, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨27, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨49284, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 13⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901349404544622270243246521216442540538522136782522524109312405661190153019867478884352⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0210_fast : w150D6Packet0210.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0210_checked : w150D6Packet0210.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0210_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0210_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0210) 32651735040000000000000 1931558400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0211 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6624, 6816, 6864, 6912, 7968, 8016], 12⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 7, 5, 9], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 8, 3, 5], ![0, 10, 1, 8, 5, 9], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [1, 1, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901349404544621386819714132024277748886848717447112407472245655000924667351858952536064⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0211_fast : w150D6Packet0211.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0211_checked : w150D6Packet0211.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0211_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0211_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0211) 32651735040000000000000 1455667200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0212 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6678, 6774, 6834, 6930, 7956, 8028], 12⟩, [⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 7, 5, 9], ![0, 10, 8, 2, 3, 5], ![0, 10, 8, 2, 7, 5], ![0, 10, 8, 7, 5, 9], ![0, 10, 11, 7, 5, 9]], [
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [1, 3, 6], [2, 4, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [3, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨20, by decide⟩],
    161390602950985728260060282036149901349404544621386819714132024277748889771720721774213308652985980731005723037227024384⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0212_fast : w150D6Packet0212.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0212_checked : w150D6Packet0212.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0212_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0212_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0212) 32651735040000000000000 895795200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0213 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6696, 6744, 6792, 6984, 7968, 8016], 12⟩, [⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 4, 9, 5], ![0, 10, 11, 4, 9, 5], ![0, 10, 8, 3, 4, 5], ![0, 10, 8, 3, 6, 5], ![0, 10, 8, 4, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2940, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [3, 4, 7, 8], [5, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨30, by decide⟩],
    161390602950985728260060282036149901349404544621386819714132024277748889771007097927860328870913162774809650656123551744⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0213_fast : w150D6Packet0213.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0213_checked : w150D6Packet0213.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0213_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0213_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0213) 32651735040000000000000 1455667200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0214 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5604, 5628, 5712, 5736, 6624, 6696], 10⟩, [⟨![558, 558, 576, 576, 660, 672], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 4, 8, 9], ![0, 6, 7, 4, 5, 9], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨35, by decide⟩],
    161390602950985728260060282036149901349404544621386819714132024277748889771765323264610367363967851711092216766832574464⟩,
  ⟨⟨⟨![3387, 3399, 3405, 3417, 3972, 4020], 6⟩, [⟨![567, 567, 567, 567, 660, 672], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨36, by decide⟩],
    161390602950985728260060282036149901349404544621386819714132024277748889771765497489181581847353828105437655520115687424⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0214_fast : w150D6Packet0214.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0214_checked : w150D6Packet0214.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0214_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0214_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0214) 32651735040000000000000 181958400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0215Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9180, 11192, 12192, 12692, 13260, 13484], 20⟩, [⟨![456, 604, 604, 604, 660, 672], 1⟩, ⟨![456, 600, 600, 600, 672, 672], 1⟩, ⟨![456, 600, 600, 600, 668, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![1368, 1808, 1808, 1808, 1980, 2028], 3⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 1, 8, 9, 6, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 3, 6, 5], ![0, 1, 11, 12, 4, 5], ![0, 1, 11, 12, 10, 5], ![0, 1, 11, 9, 6, 5], ![0, 1, 11, 9, 10, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 6, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 15, 4, 5], ![0, 16, 11, 3, 4, 5], ![0, 16, 11, 3, 6, 5], ![0, 16, 11, 12, 4, 5], ![0, 16, 11, 12, 10, 5], ![0, 16, 11, 9, 6, 5], ![0, 16, 11, 9, 10, 5], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 5], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 12, 4, 5], ![0, 16, 17, 12, 10, 5], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨39, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨17784, 0⟩⟩, [0, 6, 12, 15, 18, 24], [1, 7, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨17784, 0⟩⟩, [0, 1, 12, 13], [2, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [0, 1, 2, 6, 7, 8, 18, 19, 20, 27], [3, 4, 5, 9, 10, 11, 21, 22, 23, 28]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨44, 0⟩, ⟨44, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩], ⟨133128, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 27, 28], [12, 13, 14, 15, 16, 17, 24, 25, 26, 29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨28548, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨38, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨114192, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨38448, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨114192, 0⟩⟩, [4, 10, 22], [5, 11, 23]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨44, 0⟩, ⟨46, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨133128, 0⟩⟩, [6, 7, 18, 19], [8, 9, 20, 21]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 14⟩, ⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 38448⟩⟩, [8, 9, 20, 21], [10, 11, 22, 23]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 47484⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨15, 0⟩, ⟨14, 0⟩], ⟨42052, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 47484⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨28548, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨42, 0⟩, ⟨44, 0⟩, ⟨43, 0⟩, ⟨42, 0⟩], ⟨126156, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 9, 9, 2, 2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 2, 2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 1, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [1, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [0, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [0, 9, 9, 2, 2, 4, 4, 4, 14, 14, 14], [9, 9, 2, 2, 4, 4, 4, 14, 14, 14], [2, 10, 10, 4, 4, 4, 14, 14, 14], [10, 10, 4, 4, 4, 14, 14, 14], [8, 4, 4, 4, 14, 14, 14], [4, 4, 4, 14, 14, 14], [0, 13, 15, 15, 15], [13, 15, 15, 15], [15, 15, 15], [2, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901348455975827241599899440851495318204211483543338922881992082374564385585762041593856⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_misc : w150D6Packet0215Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_vertices01 : sliceAll w150D6Packet0215Packet.geometry.vertices (fastVertexTest w150D6Packet0215Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_vertices02 : sliceAll w150D6Packet0215Packet.geometry.vertices (fastVertexTest w150D6Packet0215Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_vertices03 : sliceAll w150D6Packet0215Packet.geometry.vertices (fastVertexTest w150D6Packet0215Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_vertices04 : sliceAll w150D6Packet0215Packet.geometry.vertices (fastVertexTest w150D6Packet0215Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_vertices05 : sliceAll w150D6Packet0215Packet.geometry.vertices (fastVertexTest w150D6Packet0215Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_vertices_all : sliceLedger w150D6Packet0215Packet.geometry.vertices (fastVertexTest w150D6Packet0215Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0215_vertices01, w150D6Packet0215_vertices02, w150D6Packet0215_vertices03, w150D6Packet0215_vertices04, w150D6Packet0215_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_vertices_all_standard : sliceLedger w150D6Packet0215Packet.geometry.vertices (w150D6Packet0215Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0215_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_planes01 : sliceAll w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_planes02 : sliceAll w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_planes03 : sliceAll w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_planes04 : sliceAll w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_planes05 : sliceAll w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_planes06 : sliceAll w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_planes_all : sliceLedger w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0215_planes01, w150D6Packet0215_planes02, w150D6Packet0215_planes03, w150D6Packet0215_planes04, w150D6Packet0215_planes05, w150D6Packet0215_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_pairs01 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_pairs02 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_pairs03 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_pairs04 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_pairs05 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_pairs06 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_pairs07 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_pairs08 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_pairs_all : sliceLedger (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0215_pairs01, w150D6Packet0215_pairs02, w150D6Packet0215_pairs03, w150D6Packet0215_pairs04, w150D6Packet0215_pairs05, w150D6Packet0215_pairs06, w150D6Packet0215_pairs07, w150D6Packet0215_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_volumes01 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_volumes02 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_volumes03 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_volumes04 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_volumes05 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_volumes06 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_volumes07 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_volumes08 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_volumes09 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_volumes10 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_volumes_all : sliceLedger (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0215_volumes01, w150D6Packet0215_volumes02, w150D6Packet0215_volumes03, w150D6Packet0215_volumes04, w150D6Packet0215_volumes05, w150D6Packet0215_volumes06, w150D6Packet0215_volumes07, w150D6Packet0215_volumes08, w150D6Packet0215_volumes09, w150D6Packet0215_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0215 : List (ChamberPacket 5) := [w150D6Packet0215Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_checked : w150D6Packet0215.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0215_misc w150D6Packet0215_vertices_all_standard w150D6Packet0215_planes_all w150D6Packet0215_pairs_all w150D6Packet0215_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0215_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0215) 32651735040000000000000 25266662400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0216Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9988, 11778, 12622, 13044, 14004, 14164], 21⟩, [⟨![1368, 1796, 1796, 1796, 2016, 2028], 3⟩, ⟨![456, 600, 600, 600, 672, 672], 1⟩, ⟨![456, 600, 600, 600, 668, 676], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 11, 7, 5], ![0, 1, 8, 11, 10, 5], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 9, 4, 5], ![0, 1, 12, 9, 10, 5], ![0, 13, 12, 3, 4, 5], ![0, 13, 12, 9, 4, 5], ![0, 13, 12, 9, 10, 5], ![0, 13, 14, 3, 4, 5], ![0, 15, 1, 12, 9, 10], ![0, 15, 1, 8, 9, 10], ![0, 15, 1, 8, 11, 10], ![0, 15, 13, 12, 9, 10], ![0, 16, 8, 6, 4, 5], ![0, 16, 8, 6, 7, 5], ![0, 16, 8, 9, 4, 5], ![0, 16, 8, 9, 10, 5], ![0, 16, 8, 11, 7, 5], ![0, 16, 8, 11, 10, 5], ![0, 16, 17, 11, 7, 5], ![0, 16, 17, 11, 10, 5], ![0, 16, 17, 15, 11, 10], ![0, 16, 17, 15, 13, 10], ![0, 16, 17, 13, 10, 5], ![0, 16, 17, 13, 14, 5], ![0, 16, 17, 15, 14, 18], ![0, 16, 17, 15, 13, 14], ![0, 16, 13, 9, 4, 5], ![0, 16, 13, 9, 10, 5], ![0, 16, 13, 14, 4, 5], ![0, 16, 15, 8, 9, 10], ![0, 16, 15, 8, 11, 10], ![0, 16, 15, 13, 9, 10]], [
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 17784⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨52128, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2712, 0⟩⟩, [0, 1, 2, 3, 4, 7, 20, 21, 24, 26], [5, 6, 8, 9, 10, 11, 22, 23, 25, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 6060⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27], [12, 13, 14, 15, 30, 31, 34, 35, 36]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27], [16, 17, 18, 19, 28, 29, 37, 38, 39]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 79452⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17784⟩⟩, [1, 3, 20], [2, 4, 21]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨52128, 0⟩⟩, [3, 4, 20, 21], [7, 8, 24, 25]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11448⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩], ⟨43992, 0⟩⟩, [5, 10, 22], [6, 11, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨11448, 0⟩⟩, [5, 6, 22, 23], [7, 8, 24, 25]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨39, 0⟩], ⟨43992, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨38, 0⟩, ⟨41, 0⟩, ⟨52, 0⟩], ⟨122772, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 57⟩, ⟨0, 57⟩, ⟨0, 57⟩, ⟨0, 55⟩], ⟨0, 163956⟩⟩, [12, 13, 14, 30, 34, 35], [15, 31, 36]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨9444, 0⟩⟩, [12, 13, 14, 15, 34, 35, 36], [16, 17, 18, 19, 37, 38, 39]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨46, 0⟩], ⟨40404, 0⟩⟩, [12, 13, 14, 15], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨52, 0⟩], ⟨122772, 0⟩⟩, [13, 34], [14, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨12, 0⟩], ⟨8064, 0⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 58⟩], ⟨0, 139404⟩⟩, [16, 17, 18, 28, 37, 38], [19, 29, 39]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 43⟩, ⟨0, 46⟩], ⟨0, 131340⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩], ⟨8064, 0⟩⟩, [17, 37], [18, 38]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 46⟩, ⟨0, 44⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 79452⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 26484⟩⟩, [26, 27], [32, 33]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 46⟩], ⟨0, 40404⟩⟩, [26, 27, 28, 29, 30, 31, 32, 33], [34, 35, 36]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨46, 0⟩, ⟨44, 0⟩, ⟨45, 0⟩, ⟨46, 0⟩], ⟨131340, 0⟩⟩, [26, 27, 28, 29, 30, 31, 32, 33], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [28, 29], [30, 31]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 46⟩], ⟨0, 131340⟩⟩, [28, 29], [32, 33]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨46, 0⟩], ⟨40404, 0⟩⟩, [30, 31], [32, 33]⟩,
      ⟨⟨![⟨129, 0⟩, ⟨135, 0⟩, ⟨135, 0⟩, ⟨135, 0⟩, ⟨92, 0⟩], ⟨363108, 0⟩⟩, [32], [33]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 2, 2, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 17, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [6, 2, 2, 7, 7, 21, 21, 21, 21, 21, 21, 21, 21, 3, 3, 3, 4, 4, 4], [2, 2, 7, 7, 21, 21, 21, 21, 21, 21, 21, 21, 3, 3, 3, 4, 4, 4], [9, 10, 10, 21, 21, 21, 21, 21, 21, 21, 21, 3, 3, 3, 4, 4, 4], [10, 10, 21, 21, 21, 21, 21, 21, 21, 21, 3, 3, 3, 4, 4, 4], [2, 21, 21, 21, 21, 21, 21, 21, 21, 3, 3, 3, 4, 4, 4], [21, 21, 21, 21, 21, 21, 21, 21, 3, 3, 3, 4, 4, 4], [2, 4, 4, 3, 3, 22, 22, 23, 23, 23, 24, 24, 24], [4, 4, 3, 3, 22, 22, 23, 23, 23, 24, 24, 24], [18, 25, 25, 26, 26, 23, 23, 23, 24, 24, 24], [25, 25, 26, 26, 23, 23, 23, 24, 24, 24], [13, 27, 27, 23, 23, 23, 24, 24, 24], [27, 27, 23, 23, 23, 24, 24, 24], [28, 23, 23, 23, 24, 24, 24], [23, 23, 23, 24, 24, 24], [16, 13, 14, 14, 14], [13, 14, 14, 14], [14, 14, 14], [20, 18], [18], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨8, by decide⟩],
    161390602950985728260060282036149901348455975827241599899440864049521674984845071010501728407415206769087467490855878656⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_misc : w150D6Packet0216Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_vertices01 : sliceAll w150D6Packet0216Packet.geometry.vertices (fastVertexTest w150D6Packet0216Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_vertices02 : sliceAll w150D6Packet0216Packet.geometry.vertices (fastVertexTest w150D6Packet0216Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_vertices03 : sliceAll w150D6Packet0216Packet.geometry.vertices (fastVertexTest w150D6Packet0216Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_vertices04 : sliceAll w150D6Packet0216Packet.geometry.vertices (fastVertexTest w150D6Packet0216Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_vertices05 : sliceAll w150D6Packet0216Packet.geometry.vertices (fastVertexTest w150D6Packet0216Packet witness150Geometry) 16 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_vertices_all : sliceLedger w150D6Packet0216Packet.geometry.vertices (fastVertexTest w150D6Packet0216Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0216_vertices01, w150D6Packet0216_vertices02, w150D6Packet0216_vertices03, w150D6Packet0216_vertices04, w150D6Packet0216_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_vertices_all_standard : sliceLedger w150D6Packet0216Packet.geometry.vertices (w150D6Packet0216Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0216_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_planes01 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_planes02 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_planes03 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_planes04 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_planes05 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_planes06 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_planes07 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_planes08 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_planes09 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_planes10 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 27 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_planes_all : sliceLedger w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0216_planes01, w150D6Packet0216_planes02, w150D6Packet0216_planes03, w150D6Packet0216_planes04, w150D6Packet0216_planes05, w150D6Packet0216_planes06, w150D6Packet0216_planes07, w150D6Packet0216_planes08, w150D6Packet0216_planes09, w150D6Packet0216_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_pairs01 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_pairs02 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_pairs03 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_pairs04 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_pairs05 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_pairs06 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_pairs07 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_pairs08 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_pairs09 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_pairs10 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_pairs_all : sliceLedger (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0216_pairs01, w150D6Packet0216_pairs02, w150D6Packet0216_pairs03, w150D6Packet0216_pairs04, w150D6Packet0216_pairs05, w150D6Packet0216_pairs06, w150D6Packet0216_pairs07, w150D6Packet0216_pairs08, w150D6Packet0216_pairs09, w150D6Packet0216_pairs10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes01 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes02 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes03 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes04 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes05 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes06 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes07 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes08 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes09 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes10 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes11 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes12 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes13 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes14 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volumes_all : sliceLedger (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0216_volumes01, w150D6Packet0216_volumes02, w150D6Packet0216_volumes03, w150D6Packet0216_volumes04, w150D6Packet0216_volumes05, w150D6Packet0216_volumes06, w150D6Packet0216_volumes07, w150D6Packet0216_volumes08, w150D6Packet0216_volumes09, w150D6Packet0216_volumes10, w150D6Packet0216_volumes11, w150D6Packet0216_volumes12, w150D6Packet0216_volumes13, w150D6Packet0216_volumes14] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0216 : List (ChamberPacket 5) := [w150D6Packet0216Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_checked : w150D6Packet0216.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0216_misc w150D6Packet0216_vertices_all_standard w150D6Packet0216_planes_all w150D6Packet0216_pairs_all w150D6Packet0216_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0216_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0216) 32651735040000000000000 171250713600 = true := by decide +kernel

end Goldbach.DS7.Finite

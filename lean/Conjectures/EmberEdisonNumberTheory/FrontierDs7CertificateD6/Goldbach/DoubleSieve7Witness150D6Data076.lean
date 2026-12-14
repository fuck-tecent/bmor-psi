import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data036
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data037

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data076 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0348Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8200, 8232, 9688, 9848, 10784, 10848], 16⟩, [⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 3, 7, 8], ![0, 1, 6, 3, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 3, 7, 8], ![0, 9, 6, 3, 8, 5], ![0, 9, 10, 11, 6, 8], ![0, 9, 10, 11, 12, 8], ![0, 9, 10, 6, 7, 8], ![0, 9, 11, 6, 4, 5], ![0, 9, 11, 6, 8, 5], ![0, 9, 11, 4, 13, 14], ![0, 9, 11, 4, 14, 5], ![0, 9, 11, 12, 8, 5], ![0, 9, 11, 12, 14, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 9, 3, 4, 5], ![0, 15, 9, 4, 13, 14], ![0, 15, 9, 4, 14, 5]], [
      ⟨⟨![⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 79128⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 16], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩], ⟨30216, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨51540, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨0, 19200⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [4, 5, 6, 17], [10, 11, 12, 13, 14, 15, 18, 19]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨80040, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 51540⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1352, 0⟩⟩, [7, 10, 11], [8, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨54684, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨90, 0⟩], ⟨6156, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 90⟩], ⟨0, 6156⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨57388, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨86, 0⟩], ⟨3452, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [9, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [10, 11, 12, 12, 12, 12, 12, 12, 8, 8, 8, 8], [11, 12, 12, 12, 12, 12, 12, 8, 8, 8, 8], [12, 12, 12, 12, 12, 12, 8, 8, 8, 8], [13, 14, 14, 10, 10, 8, 8, 8, 8], [14, 14, 10, 10, 8, 8, 8, 8], [15, 16, 16, 8, 8, 8, 8], [16, 16, 8, 8, 8, 8], [17, 8, 8, 8, 8], [8, 8, 8, 8], [1, 1, 1], [7, 7], [18], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨6, by decide⟩],
    161390602950985728260060282036118072660851465084624157373274979644987352316026545360286489873912955253772415083720212480⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_misc : w150D6Packet0348Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_vertices01 : sliceAll w150D6Packet0348Packet.geometry.vertices (fastVertexTest w150D6Packet0348Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_vertices02 : sliceAll w150D6Packet0348Packet.geometry.vertices (fastVertexTest w150D6Packet0348Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_vertices03 : sliceAll w150D6Packet0348Packet.geometry.vertices (fastVertexTest w150D6Packet0348Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_vertices04 : sliceAll w150D6Packet0348Packet.geometry.vertices (fastVertexTest w150D6Packet0348Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_vertices_all : sliceLedger w150D6Packet0348Packet.geometry.vertices (fastVertexTest w150D6Packet0348Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0348_vertices01, w150D6Packet0348_vertices02, w150D6Packet0348_vertices03, w150D6Packet0348_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_vertices_all_standard : sliceLedger w150D6Packet0348Packet.geometry.vertices (w150D6Packet0348Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0348_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_planes01 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_planes02 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_planes03 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_planes04 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_planes05 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_planes06 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_planes07 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 18 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_planes_all : sliceLedger w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0348_planes01, w150D6Packet0348_planes02, w150D6Packet0348_planes03, w150D6Packet0348_planes04, w150D6Packet0348_planes05, w150D6Packet0348_planes06, w150D6Packet0348_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_pairs01 : sliceAll (List.range w150D6Packet0348Packet.geometry.faces.length) w150D6Packet0348Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_pairs02 : sliceAll (List.range w150D6Packet0348Packet.geometry.faces.length) w150D6Packet0348Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_pairs03 : sliceAll (List.range w150D6Packet0348Packet.geometry.faces.length) w150D6Packet0348Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_pairs04 : sliceAll (List.range w150D6Packet0348Packet.geometry.faces.length) w150D6Packet0348Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_pairs05 : sliceAll (List.range w150D6Packet0348Packet.geometry.faces.length) w150D6Packet0348Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_pairs_all : sliceLedger (List.range w150D6Packet0348Packet.geometry.faces.length) w150D6Packet0348Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0348_pairs01, w150D6Packet0348_pairs02, w150D6Packet0348_pairs03, w150D6Packet0348_pairs04, w150D6Packet0348_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_volumes01 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_volumes02 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_volumes03 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_volumes04 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_volumes05 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_volumes06 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_volumes07 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_volumes_all : sliceLedger (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0348_volumes01, w150D6Packet0348_volumes02, w150D6Packet0348_volumes03, w150D6Packet0348_volumes04, w150D6Packet0348_volumes05, w150D6Packet0348_volumes06, w150D6Packet0348_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0348 : List (ChamberPacket 5) := [w150D6Packet0348Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_checked : w150D6Packet0348.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0348_misc w150D6Packet0348_vertices_all_standard w150D6Packet0348_planes_all w150D6Packet0348_pairs_all w150D6Packet0348_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0348_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0348) 32651735040000000000000 1640448000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0349Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11292, 11340, 13338, 13386, 14820, 15024], 22⟩, [⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 8], ![0, 1, 2, 3, 6, 8], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 6, 8], ![0, 1, 10, 2, 7, 8], ![0, 1, 10, 2, 9, 8], ![0, 1, 10, 7, 11, 12], ![0, 1, 10, 7, 8, 12], ![0, 1, 10, 13, 9, 8], ![0, 1, 10, 13, 8, 12], ![0, 1, 14, 10, 2, 9], ![0, 1, 14, 10, 13, 9], ![0, 1, 14, 2, 4, 5], ![0, 1, 14, 2, 9, 5], ![0, 15, 10, 2, 7, 8], ![0, 15, 10, 2, 9, 8], ![0, 15, 10, 7, 11, 12], ![0, 15, 10, 7, 8, 12], ![0, 15, 10, 13, 9, 8], ![0, 15, 10, 13, 8, 12], ![0, 15, 16, 10, 11, 12], ![0, 15, 16, 10, 13, 12], ![0, 15, 16, 17, 10, 13], ![0, 15, 17, 10, 2, 9], ![0, 15, 17, 10, 13, 9], ![0, 15, 17, 18, 2, 9], ![0, 19, 17, 10, 2, 9], ![0, 19, 17, 10, 13, 9], ![0, 19, 17, 18, 2, 9], ![0, 19, 20, 18, 2, 9], ![0, 21, 14, 10, 2, 9], ![0, 21, 14, 10, 13, 9], ![0, 21, 14, 2, 4, 5], ![0, 21, 14, 2, 9, 5], ![0, 21, 19, 10, 2, 9], ![0, 21, 19, 10, 13, 9], ![0, 21, 19, 20, 2, 9], ![0, 21, 19, 14, 10, 13], ![0, 16, 1, 10, 11, 12], ![0, 16, 1, 10, 13, 12], ![0, 16, 1, 14, 10, 13], ![0, 16, 19, 14, 10, 13], ![0, 16, 19, 17, 10, 13]], [
      ⟨⟨![⟨0, 24⟩, ⟨0, 24⟩, ⟨0, 69⟩, ⟨23, 0⟩, ⟨0, 24⟩], ⟨0, 68856⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 12⟩], ⟨0, 34428⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 1, 14, 34], [4, 5, 15, 35]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 91⟩, ⟨0, 0⟩, ⟨0, 92⟩, ⟨0, 45⟩], ⟨0, 132900⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 10116⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 36, 37, 38]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 96⟩, ⟨0, 1⟩, ⟨0, 97⟩, ⟨0, 97⟩], ⟨0, 174600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [28, 29, 30, 31]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 91⟩, ⟨0, 0⟩, ⟨0, 92⟩, ⟨0, 92⟩], ⟨0, 164484⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2924⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35], [39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨12, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨12, 0⟩], ⟨34428, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 660⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 45⟩, ⟨0, 41⟩, ⟨0, 45⟩], ⟨0, 128940⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨17, 0⟩, ⟨81, 0⟩, ⟨51, 0⟩], ⟨146484, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 245⟩, ⟨0, 49⟩, ⟨0, 241⟩, ⟨0, 147⟩], ⟨0, 427188⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [6, 7, 12, 32], [10, 11, 13, 33]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨146484, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨245, 0⟩, ⟨0, 0⟩, ⟨290, 0⟩, ⟨147, 0⟩], ⟨427188, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 2640⟩⟩, [8, 9, 18, 19, 22, 40], [10, 11, 20, 21, 23, 41]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 233⟩, ⟨0, 47⟩, ⟨0, 231⟩, ⟨0, 141⟩], ⟨0, 409644⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [12, 13, 32, 33], [14, 15, 34, 35]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 12744⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [16, 17], [20, 21]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [16, 17, 18, 19, 20, 21], [22, 23, 24]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 16⟩, ⟨15, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 12744⟩⟩, [16, 17, 18, 19, 20, 21], [25, 26, 27]⟩,
      ⟨⟨![⟨96, 0⟩, ⟨0, 0⟩, ⟨91, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨98136, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31]⟩,
      ⟨⟨![⟨97, 0⟩, ⟨5, 0⟩, ⟨92, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨108252, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨5612, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨45, 0⟩, ⟨0, 98⟩], ⟨0, 68496⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨32904, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 49⟩, ⟨47, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 2640⟩⟩, [22, 23, 40, 41], [24, 42]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 49⟩], ⟨0, 34248⟩⟩, [22, 23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [25, 28], [26, 29]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 16⟩, ⟨15, 0⟩, ⟨0, 17⟩, ⟨0, 49⟩], ⟨0, 34248⟩⟩, [25, 26, 28, 29], [27, 30]⟩,
      ⟨⟨![⟨96, 0⟩, ⟨0, 0⟩, ⟨91, 0⟩, ⟨0, 5⟩, ⟨0, 101⟩], ⟨33624, 0⟩⟩, [28, 29, 30], [31]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨24, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨68184, 0⟩⟩, [28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [28, 29, 30, 31], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨46, 0⟩], ⟨29980, 0⟩⟩, [32, 33, 34, 35, 36, 37, 38, 39], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨12804, 0⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 9⟩], ⟨0, 12804⟩⟩, [36, 37], [38]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4268, 0⟩⟩, [36, 37, 38], [39]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 98⟩, ⟨0, 0⟩, ⟨0, 102⟩, ⟨0, 235⟩], ⟨0, 269044⟩⟩, [40, 41, 42], [43]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 98⟩, ⟨0, 4⟩, ⟨0, 102⟩, ⟨0, 245⟩], ⟨0, 280268⟩⟩, [40, 41, 42], [44]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 245⟩], ⟨0, 277628⟩⟩, [43], [44]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [9, 10, 10, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [10, 10, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [12, 13, 13, 14, 14, 15, 15, 15, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [13, 13, 14, 14, 15, 15, 15, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [16, 17, 17, 15, 15, 15, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [17, 17, 15, 15, 15, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [18, 15, 15, 15, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [15, 15, 15, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [14, 19, 19, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [19, 19, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [28, 17, 17, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [17, 17, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [29, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [17, 30, 31, 31, 31, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [30, 31, 31, 31, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [31, 31, 31, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [32, 33, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [33, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [32, 33, 34, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36], [33, 34, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36], [34, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36], [35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36], [14, 19, 19, 5, 5, 5, 8, 37, 37, 37, 37, 37], [19, 19, 5, 5, 5, 8, 37, 37, 37, 37, 37], [2, 5, 5, 5, 8, 37, 37, 37, 37, 37], [5, 5, 5, 8, 37, 37, 37, 37, 37], [38, 39, 40, 37, 37, 37, 37, 37], [39, 40, 37, 37, 37, 37, 37], [40, 37, 37, 37, 37, 37], [37, 37, 37, 37, 37], [17, 30, 41, 42], [30, 41, 42], [41, 42], [43], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0624 w150MassD6Chunk0624_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0624 w150MassD6Chunk0624_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0624 w150MassD6Chunk0624_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0624 w150MassD6Chunk0624_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0624 w150MassD6Chunk0624_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072660851465084624157373274979644987352316784770697036528366967644190054981194429235200⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_misc : w150D6Packet0349Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_vertices01 : sliceAll w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_vertices02 : sliceAll w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_vertices03 : sliceAll w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_vertices04 : sliceAll w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_vertices05 : sliceAll w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_vertices06 : sliceAll w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 20 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_vertices_all : sliceLedger w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0349_vertices01, w150D6Packet0349_vertices02, w150D6Packet0349_vertices03, w150D6Packet0349_vertices04, w150D6Packet0349_vertices05, w150D6Packet0349_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_vertices_all_standard : sliceLedger w150D6Packet0349Packet.geometry.vertices (w150D6Packet0349Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0349_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes01 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes02 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes03 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes04 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes05 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes06 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes07 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes08 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes09 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes10 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes11 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes12 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes13 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes14 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes15 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 42 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_planes_all : sliceLedger w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0349_planes01, w150D6Packet0349_planes02, w150D6Packet0349_planes03, w150D6Packet0349_planes04, w150D6Packet0349_planes05, w150D6Packet0349_planes06, w150D6Packet0349_planes07, w150D6Packet0349_planes08, w150D6Packet0349_planes09, w150D6Packet0349_planes10, w150D6Packet0349_planes11, w150D6Packet0349_planes12, w150D6Packet0349_planes13, w150D6Packet0349_planes14, w150D6Packet0349_planes15] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs01 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs02 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs03 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs04 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs05 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs06 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs07 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs08 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs09 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs10 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs11 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs12 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 44 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_pairs_all : sliceLedger (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0349_pairs01, w150D6Packet0349_pairs02, w150D6Packet0349_pairs03, w150D6Packet0349_pairs04, w150D6Packet0349_pairs05, w150D6Packet0349_pairs06, w150D6Packet0349_pairs07, w150D6Packet0349_pairs08, w150D6Packet0349_pairs09, w150D6Packet0349_pairs10, w150D6Packet0349_pairs11, w150D6Packet0349_pairs12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes01 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes02 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes03 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes04 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes05 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes06 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes07 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes08 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes09 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes10 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes11 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes12 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes13 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes14 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes15 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volumes_all : sliceLedger (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0349_volumes01, w150D6Packet0349_volumes02, w150D6Packet0349_volumes03, w150D6Packet0349_volumes04, w150D6Packet0349_volumes05, w150D6Packet0349_volumes06, w150D6Packet0349_volumes07, w150D6Packet0349_volumes08, w150D6Packet0349_volumes09, w150D6Packet0349_volumes10, w150D6Packet0349_volumes11, w150D6Packet0349_volumes12, w150D6Packet0349_volumes13, w150D6Packet0349_volumes14, w150D6Packet0349_volumes15] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0349 : List (ChamberPacket 5) := [w150D6Packet0349Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_checked : w150D6Packet0349.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0349_misc w150D6Packet0349_vertices_all_standard w150D6Packet0349_planes_all w150D6Packet0349_pairs_all w150D6Packet0349_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0349_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0349) 32651735040000000000000 3525120000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0350 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5560, 5580, 5610, 5630, 6740, 6880], 10⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨912, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨10, by decide⟩],
    161390602950985728260060282036118072660851465084624157373274979644987352316784944921607742850353620584400419947712348160⟩,
  ⟨⟨⟨![5546, 5630, 5646, 5662, 6740, 6776], 10⟩, [⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 8, 6, 7], ![0, 9, 1, 8, 6, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 3, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨15, by decide⟩],
    161390602950985728260060282036118072660851465083740733840885787480195700643365435286919891300216983924569313185902886912⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0350_fast : w150D6Packet0350.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0350_checked : w150D6Packet0350.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0350_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0350_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0350) 32651735040000000000000 42739200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0351 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7238, 7294, 7318, 7374, 8756, 8820], 13⟩, [⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 8, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 6, 3, 5], ![0, 9, 10, 6, 5, 7], ![0, 9, 10, 11, 5, 7], ![0, 9, 12, 8, 6, 7], ![0, 9, 12, 10, 6, 7], ![0, 9, 12, 10, 11, 7], ![0, 9, 2, 6, 3, 5], ![0, 9, 2, 6, 5, 7], ![0, 9, 2, 8, 6, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [0, 4], [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1124⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [1, 5, 11], [2, 6, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4268⟩⟩, [1, 2, 5, 6, 7, 11, 12], [3, 8, 9, 10, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨1132, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1132⟩⟩, [5, 6, 7], [11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨7404, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [9], [10]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 5, 4, 4, 4, 6, 6, 6], [5, 4, 4, 4, 6, 6, 6], [4, 4, 4, 6, 6, 6], [7, 7, 8, 8, 8], [9, 8, 8, 8], [8, 8, 8], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨29, by decide⟩],
    161390602950985728260060282036118072660851465083740733840885787480195703566368709948725727707547963730907684364177375232⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0351_fast : w150D6Packet0351.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0351_checked : w150D6Packet0351.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0351_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0351_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0351) 32651735040000000000000 36864000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0352 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5580, 5596, 5612, 5696, 6740, 6776], 10⟩, [⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 2, 3, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1352, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨34, by decide⟩],
    161390602950985728260060282036118072660851465083740733840885787480195703565655086102372747925475145774711611983073902592⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0352_fast : w150D6Packet0352.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0352_checked : w150D6Packet0352.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0352_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0352_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0352) 32651735040000000000000 18432000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0353 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7814, 7842, 7888, 7916, 9428, 9512], 14⟩, [⟨![558, 558, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 6, 5, 9], ![0, 1, 3, 6, 10, 9], ![0, 11, 1, 2, 7, 8], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 3, 6, 5], ![0, 12, 2, 7, 6, 5], ![0, 12, 2, 7, 8, 5], ![0, 12, 11, 2, 7, 8], ![0, 12, 11, 7, 6, 5], ![0, 12, 11, 7, 8, 5], ![0, 12, 11, 13, 6, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 8], [1, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 1, 8, 9], [2, 3, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨7656, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2924⟩⟩, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], [7, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 9000⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [2, 10], [3, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨7656, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3152⟩⟩, [7], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 10116⟩⟩, [8, 9, 10, 11], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4268⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨12804, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 9⟩], ⟨0, 12804⟩⟩, [13, 14], [15]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 3, 4, 4, 4, 4, 4, 4, 4, 4], [7, 3, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 8, 8, 8, 8, 8], [0, 1, 1, 3, 9, 9, 9], [1, 1, 3, 9, 9, 9], [5, 3, 9, 9, 9], [3, 9, 9, 9], [10, 10, 10], [11, 12], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨50, by decide⟩],
    161390602950985728260060282036118072660851465083740733840885787480195703566413311439122786418529834710994178093782925312⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0353_fast : w150D6Packet0353.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0353_checked : w150D6Packet0353.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0353_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0353_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0353) 32651735040000000000000 23040000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0354 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7263, 7287, 7299, 7323, 8756, 8872], 13⟩, [⟨![563, 563, 563, 563, 672, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 1, 8, 9, 6, 5], ![0, 1, 8, 9, 10, 5], ![0, 11, 1, 2, 3, 4], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 2, 7, 6, 5], ![0, 11, 12, 7, 6, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2924⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 10116⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 5612⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 15⟩], ⟨0, 16836⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨4, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 15⟩], ⟨0, 16836⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 15⟩], ⟨0, 16836⟩⟩, [7, 8, 9], [10]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 4, 4, 4, 4], [1, 2, 2, 2, 3, 4, 4, 4, 4], [2, 2, 2, 3, 4, 4, 4, 4], [5, 5, 3, 4, 4, 4, 4], [6, 3, 4, 4, 4, 4], [3, 4, 4, 4, 4], [7, 7, 7, 7], [8, 9, 10], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660851465083740733840885787480195703566413485663694000901915811105339616847066038272⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0354_fast : w150D6Packet0354.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0354_checked : w150D6Packet0354.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0354_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0354_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0354) 32651735040000000000000 24249600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0355 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4696, 5036, 5240, 5648, 6740, 8640], 10⟩, [⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![456, 524, 524, 524, 676, 896], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 4, 8, 5], ![0, 6, 7, 4, 9, 8], ![0, 6, 7, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 51⟩], ⟨0, 37620⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 51⟩], ⟨0, 34272⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩], ⟨32904, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨51, 0⟩], ⟨32904, 0⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨9, by decide⟩],
    161390602950985728260060282036118072660614322885869807153844161764980300342983913385813360203573631203195003786804330496⟩,
  ⟨⟨⟨![4798, 4934, 5138, 5546, 6740, 8844], 10⟩, [⟨![507, 507, 507, 507, 672, 900], 1⟩, ⟨![507, 507, 507, 507, 676, 896], 1⟩, ⟨![456, 524, 524, 524, 676, 896], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 4, 8, 5], ![0, 6, 7, 4, 9, 8], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 28188⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 28188⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 51⟩], ⟨0, 34272⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨51, 0⟩], ⟨28188, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0628 w150MassD6Chunk0628_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0628 w150MassD6Chunk0628_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0628 w150MassD6Chunk0628_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0628 w150MassD6Chunk0628_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0628 w150MassD6Chunk0628_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660614322885869807153844186873387241889706968728971053034239295612612278043315011584⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0355_fast : w150D6Packet0355.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0355_checked : w150D6Packet0355.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0355_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0355_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0355) 32651735040000000000000 649459296000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0356 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4798, 5002, 5308, 5716, 6740, 8436], 10⟩, [⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 5], ![0, 6, 3, 7, 4, 5], ![0, 6, 3, 9, 7, 8], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 40764⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩], ⟨37620, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 51⟩], ⟨0, 34272⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩], ⟨37620, 0⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0629 w150MassD6Chunk0629_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0629 w150MassD6Chunk0629_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0629 w150MassD6Chunk0629_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0629 w150MassD6Chunk0629_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0629 w150MassD6Chunk0629_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660614322885869807153843760030469235595415027895290274912923000652446839563572215808⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0356_fast : w150D6Packet0356.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0356_checked : w150D6Packet0356.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0356_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0356_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0356) 32651735040000000000000 324729648000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0357Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7934, 8282, 8456, 9216, 10784, 12928], 16⟩, [⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 3, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 14, 2, 3, 5], ![0, 13, 14, 2, 7, 5], ![0, 13, 14, 11, 3, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 3, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 106⟩, ⟨0, 0⟩, ⟨0, 68⟩, ⟨0, 969⟩], ⟨0, 761940⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 969⟩], ⟨0, 698328⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨57, 0⟩], ⟨44820, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨19, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨47160, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 106⟩, ⟨57, 0⟩, ⟨0, 11⟩, ⟨0, 969⟩], ⟨0, 698328⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩, ⟨102, 0⟩], ⟨216720, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 33⟩], ⟨0, 16020⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨143514, 0⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨143514, 0⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 182⟩, ⟨0, 34⟩, ⟨0, 102⟩, ⟨0, 1173⟩], ⟨0, 1006740⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨36414, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨69, 0⟩], ⟨59220, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34272⟩⟩, [9, 11], [10, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4158, 0⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨36414, 0⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 10⟩, ⟨0, 6⟩, ⟨33, 0⟩], ⟨9324, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 33⟩], ⟨0, 9324⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 10, 10, 10, 10, 10, 10, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 13, 13, 14, 14, 15, 15, 15], [13, 13, 14, 14, 15, 15, 15], [8, 16, 16, 15, 15, 15], [16, 16, 15, 15, 15], [13, 15, 15, 15], [15, 15, 15], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0630 w150MassD6Chunk0630_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0630 w150MassD6Chunk0630_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0630 w150MassD6Chunk0630_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0630 w150MassD6Chunk0630_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0630 w150MassD6Chunk0630_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨14, by decide⟩],
    161390602950985728260060282036118072660614322885869807153740915995636660217780342321380440506361579660844741921624555520⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_misc : w150D6Packet0357Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_vertices01 : sliceAll w150D6Packet0357Packet.geometry.vertices (fastVertexTest w150D6Packet0357Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_vertices02 : sliceAll w150D6Packet0357Packet.geometry.vertices (fastVertexTest w150D6Packet0357Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_vertices03 : sliceAll w150D6Packet0357Packet.geometry.vertices (fastVertexTest w150D6Packet0357Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_vertices04 : sliceAll w150D6Packet0357Packet.geometry.vertices (fastVertexTest w150D6Packet0357Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_vertices_all : sliceLedger w150D6Packet0357Packet.geometry.vertices (fastVertexTest w150D6Packet0357Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0357_vertices01, w150D6Packet0357_vertices02, w150D6Packet0357_vertices03, w150D6Packet0357_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_vertices_all_standard : sliceLedger w150D6Packet0357Packet.geometry.vertices (w150D6Packet0357Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0357_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_planes01 : sliceAll w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_planes02 : sliceAll w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_planes03 : sliceAll w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_planes04 : sliceAll w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_planes05 : sliceAll w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_planes06 : sliceAll w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 15 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_planes_all : sliceLedger w150D6Packet0357Packet.geometry.planes (fun G => G.check w150D6Packet0357Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0357_planes01, w150D6Packet0357_planes02, w150D6Packet0357_planes03, w150D6Packet0357_planes04, w150D6Packet0357_planes05, w150D6Packet0357_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_pairs01 : sliceAll (List.range w150D6Packet0357Packet.geometry.faces.length) w150D6Packet0357Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_pairs02 : sliceAll (List.range w150D6Packet0357Packet.geometry.faces.length) w150D6Packet0357Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_pairs03 : sliceAll (List.range w150D6Packet0357Packet.geometry.faces.length) w150D6Packet0357Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_pairs04 : sliceAll (List.range w150D6Packet0357Packet.geometry.faces.length) w150D6Packet0357Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_pairs05 : sliceAll (List.range w150D6Packet0357Packet.geometry.faces.length) w150D6Packet0357Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_pairs_all : sliceLedger (List.range w150D6Packet0357Packet.geometry.faces.length) w150D6Packet0357Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0357_pairs01, w150D6Packet0357_pairs02, w150D6Packet0357_pairs03, w150D6Packet0357_pairs04, w150D6Packet0357_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_volumes01 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_volumes02 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_volumes03 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_volumes04 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_volumes05 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_volumes06 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_volumes07 : sliceAll (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_volumes_all : sliceLedger (List.finRange w150D6Packet0357Packet.masses.length) (w150D6Packet0357Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0357_volumes01, w150D6Packet0357_volumes02, w150D6Packet0357_volumes03, w150D6Packet0357_volumes04, w150D6Packet0357_volumes05, w150D6Packet0357_volumes06, w150D6Packet0357_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0357 : List (ChamberPacket 5) := [w150D6Packet0357Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_checked : w150D6Packet0357.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0357_misc w150D6Packet0357_vertices_all_standard w150D6Packet0357_planes_all w150D6Packet0357_pairs_all w150D6Packet0357_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0357_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0357) 32651735040000000000000 209674591200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0358Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10094, 10626, 10892, 11060, 13480, 15848], 20⟩, [⟨![1071, 1071, 1071, 1071, 1344, 1572], 2⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![513, 513, 558, 558, 672, 786], 1⟩, ⟨![511, 511, 558, 558, 676, 786], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![1069, 1069, 1069, 1069, 1352, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 3, 5, 8], ![0, 1, 2, 3, 9, 8], ![0, 1, 2, 7, 5, 8], ![0, 1, 2, 7, 10, 8], ![0, 1, 2, 11, 9, 8], ![0, 1, 2, 11, 10, 8], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 3, 5, 8], ![0, 1, 12, 3, 9, 8], ![0, 13, 1, 6, 4, 5], ![0, 13, 1, 6, 7, 5], ![0, 13, 1, 7, 5, 8], ![0, 13, 1, 7, 10, 8], ![0, 13, 1, 12, 4, 5], ![0, 13, 1, 12, 5, 8], ![0, 13, 14, 7, 5, 8], ![0, 13, 14, 7, 10, 8], ![0, 13, 14, 15, 5, 8], ![0, 13, 16, 12, 4, 5], ![0, 13, 16, 12, 5, 8], ![0, 13, 16, 15, 5, 8], ![0, 17, 12, 3, 4, 5], ![0, 17, 12, 3, 5, 8], ![0, 17, 12, 3, 9, 8], ![0, 17, 16, 12, 4, 5], ![0, 17, 16, 12, 5, 8], ![0, 17, 16, 15, 5, 8]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 22⟩], ⟨21630, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47838⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 23⟩, ⟨46, 0⟩], ⟨0, 5502⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨72828, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨69, 0⟩], ⟨59220, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 26208⟩⟩, [1, 12], [2, 13]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 49⟩, ⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 143514⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨46, 0⟩, ⟨170, 0⟩, ⟨102, 0⟩, ⟨0, 561⟩], ⟨0, 158508⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 182⟩, ⟨0, 34⟩, ⟨0, 102⟩, ⟨0, 1173⟩], ⟨0, 1006740⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨182, 0⟩, ⟨136, 0⟩, ⟨0, 0⟩, ⟨1173, 0⟩], ⟨1006740, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 51⟩], ⟨0, 70686⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 36414⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34272⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 945⟩, ⟨0, 1129⟩, ⟨0, 1037⟩, ⟨0, 1173⟩, ⟨0, 0⟩], ⟨0, 2294082⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 315⟩, ⟨0, 315⟩, ⟨0, 407⟩, ⟨0, 391⟩, ⟨0, 0⟩], ⟨0, 764694⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 34⟩], ⟨0, 22848⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨4, 0⟩], ⟨2688, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨26, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨72828, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨8316, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19], [20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨45, 0⟩], ⟨25956, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 102⟩], ⟨0, 68544⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨51, 0⟩], ⟨34272, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [16, 21, 27], [17, 22, 28]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4158⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨45, 0⟩], ⟨25956, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨86, 0⟩, ⟨157, 0⟩, ⟨63, 0⟩, ⟨102, 0⟩], ⟨287028, 0⟩⟩, [21, 22, 27, 28], [23, 29]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 143514⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨157, 0⟩, ⟨63, 0⟩, ⟨102, 0⟩], ⟨287028, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 143514⟩⟩, [25], [26]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [6, 7, 7, 8, 8, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [7, 7, 8, 8, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [10, 11, 11, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [11, 11, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [12, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [20, 21, 21, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [21, 21, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [22, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [23, 18, 24, 24, 24, 19, 19, 19, 19, 19, 19], [18, 24, 24, 24, 19, 19, 19, 19, 19, 19], [24, 24, 24, 19, 19, 19, 19, 19, 19], [22, 25, 19, 19, 19, 19, 19, 19], [25, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19], [26, 26, 27, 27, 27], [28, 27, 27, 27], [27, 27, 27], [22, 25], [25], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨22, by decide⟩],
    161390602950985728260060282036118072660614322885869800413754249207976711551026570566472772097075474025701621645738770432⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_misc : w150D6Packet0358Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_vertices01 : sliceAll w150D6Packet0358Packet.geometry.vertices (fastVertexTest w150D6Packet0358Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_vertices02 : sliceAll w150D6Packet0358Packet.geometry.vertices (fastVertexTest w150D6Packet0358Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_vertices03 : sliceAll w150D6Packet0358Packet.geometry.vertices (fastVertexTest w150D6Packet0358Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_vertices04 : sliceAll w150D6Packet0358Packet.geometry.vertices (fastVertexTest w150D6Packet0358Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_vertices05 : sliceAll w150D6Packet0358Packet.geometry.vertices (fastVertexTest w150D6Packet0358Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_vertices_all : sliceLedger w150D6Packet0358Packet.geometry.vertices (fastVertexTest w150D6Packet0358Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0358_vertices01, w150D6Packet0358_vertices02, w150D6Packet0358_vertices03, w150D6Packet0358_vertices04, w150D6Packet0358_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_vertices_all_standard : sliceLedger w150D6Packet0358Packet.geometry.vertices (w150D6Packet0358Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0358_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_planes01 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_planes02 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_planes03 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_planes04 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_planes05 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_planes06 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_planes07 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_planes08 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_planes09 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_planes10 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 27 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_planes_all : sliceLedger w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0358_planes01, w150D6Packet0358_planes02, w150D6Packet0358_planes03, w150D6Packet0358_planes04, w150D6Packet0358_planes05, w150D6Packet0358_planes06, w150D6Packet0358_planes07, w150D6Packet0358_planes08, w150D6Packet0358_planes09, w150D6Packet0358_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_pairs01 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_pairs02 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_pairs03 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_pairs04 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_pairs05 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_pairs06 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_pairs07 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_pairs08 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_pairs_all : sliceLedger (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0358_pairs01, w150D6Packet0358_pairs02, w150D6Packet0358_pairs03, w150D6Packet0358_pairs04, w150D6Packet0358_pairs05, w150D6Packet0358_pairs06, w150D6Packet0358_pairs07, w150D6Packet0358_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_volumes01 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_volumes02 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_volumes03 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_volumes04 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_volumes05 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_volumes06 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_volumes07 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_volumes08 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_volumes09 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_volumes10 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_volumes_all : sliceLedger (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0358_volumes01, w150D6Packet0358_volumes02, w150D6Packet0358_volumes03, w150D6Packet0358_volumes04, w150D6Packet0358_volumes05, w150D6Packet0358_volumes06, w150D6Packet0358_volumes07, w150D6Packet0358_volumes08, w150D6Packet0358_volumes09, w150D6Packet0358_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0358 : List (ChamberPacket 5) := [w150D6Packet0358Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_checked : w150D6Packet0358.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0358_misc w150D6Packet0358_vertices_all_standard w150D6Packet0358_planes_all w150D6Packet0358_pairs_all w150D6Packet0358_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0358_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0358) 32651735040000000000000 34384669200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0359 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6536, 6872, 7176, 7784, 9448, 12584], 14⟩, [⟨![456, 456, 456, 656, 676, 900], 1⟩, ⟨![507, 507, 507, 507, 672, 900], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 524, 524, 524, 676, 896], 1⟩, ⟨![507, 507, 507, 507, 676, 896], 1⟩, ⟨![456, 456, 556, 556, 676, 900], 1⟩, ⟨![506, 506, 506, 506, 676, 900], 1⟩, ⟨![1368, 1568, 1568, 1568, 2028, 2700], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 4, 6, 7], ![0, 1, 4, 6, 8, 7], ![0, 9, 1, 2, 3, 6], ![0, 9, 1, 2, 6, 7], ![0, 9, 1, 6, 8, 7], ![0, 9, 10, 11, 2, 7], ![0, 9, 10, 1, 2, 7], ![0, 9, 10, 1, 8, 7]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨36300, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨36300, 0⟩⟩, [0, 1, 4], [2, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨36300, 0⟩⟩, [0, 1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 50⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 101400⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 48⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 101400⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨34408, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [1, 2, 4, 4, 4], [2, 4, 4, 4], [4, 4, 4], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0633 w150MassD6Chunk0633_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0633 w150MassD6Chunk0633_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0633 w150MassD6Chunk0633_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0633 w150MassD6Chunk0633_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0633 w150MassD6Chunk0633_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0634 w150MassD6Chunk0634_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0634 w150MassD6Chunk0634_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0634 w150MassD6Chunk0634_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0634 w150MassD6Chunk0634_checked ⟨3, by decide⟩],
    161390602950985728260060282036118072660614322885869807153844187265706100351374516468707891984718446618721262946165456896⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0359_fast : w150D6Packet0359.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0359_checked : w150D6Packet0359.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0359_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0359_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0359) 32651735040000000000000 24974476800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0360Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7485, 7863, 8946, 9518, 10784, 13004], 16⟩, [⟨![456, 456, 615, 615, 672, 786], 1⟩, ⟨![456, 456, 564, 564, 672, 888], 1⟩, ⟨![456, 456, 562, 562, 676, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 456, 613, 613, 676, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 3, 6, 4, 5], ![0, 13, 3, 6, 7, 5], ![0, 13, 3, 8, 6, 7], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 6, 7, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 31104⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3, 8, 9, 10], [4, 5, 6, 7, 17, 18, 19]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨15, 0⟩, ⟨49, 0⟩, ⟨15, 0⟩], ⟨80448, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 31104⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 32928⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨102, 0⟩, ⟨47, 0⟩, ⟨149, 0⟩, ⟨98, 0⟩], ⟨279420, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 24132⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨139710, 0⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨139710, 0⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 424⟩], ⟨0, 304608⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 424⟩], ⟨0, 320112⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩], ⟨80448, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 31104⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3486, 0⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩], ⟨80448, 0⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨24132, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 24132⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11, 11, 1, 1, 1], [10, 11, 11, 11, 11, 11, 11, 1, 1, 1], [11, 11, 11, 11, 11, 11, 1, 1, 1], [12, 13, 13, 14, 14, 15, 15, 15], [13, 13, 14, 14, 15, 15, 15], [8, 16, 16, 15, 15, 15], [16, 16, 15, 15, 15], [13, 15, 15, 15], [15, 15, 15], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0634 w150MassD6Chunk0634_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0635 w150MassD6Chunk0635_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0635 w150MassD6Chunk0635_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0635 w150MassD6Chunk0635_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0635 w150MassD6Chunk0635_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0635 w150MassD6Chunk0635_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072660614322885869807153830904526115163673210517973980331128716846634151138467606691840⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_misc : w150D6Packet0360Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_vertices01 : sliceAll w150D6Packet0360Packet.geometry.vertices (fastVertexTest w150D6Packet0360Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_vertices02 : sliceAll w150D6Packet0360Packet.geometry.vertices (fastVertexTest w150D6Packet0360Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_vertices03 : sliceAll w150D6Packet0360Packet.geometry.vertices (fastVertexTest w150D6Packet0360Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_vertices04 : sliceAll w150D6Packet0360Packet.geometry.vertices (fastVertexTest w150D6Packet0360Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_vertices_all : sliceLedger w150D6Packet0360Packet.geometry.vertices (fastVertexTest w150D6Packet0360Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0360_vertices01, w150D6Packet0360_vertices02, w150D6Packet0360_vertices03, w150D6Packet0360_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_vertices_all_standard : sliceLedger w150D6Packet0360Packet.geometry.vertices (w150D6Packet0360Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0360_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_planes01 : sliceAll w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_planes02 : sliceAll w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_planes03 : sliceAll w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_planes04 : sliceAll w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_planes05 : sliceAll w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_planes06 : sliceAll w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 15 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_planes_all : sliceLedger w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0360_planes01, w150D6Packet0360_planes02, w150D6Packet0360_planes03, w150D6Packet0360_planes04, w150D6Packet0360_planes05, w150D6Packet0360_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_pairs01 : sliceAll (List.range w150D6Packet0360Packet.geometry.faces.length) w150D6Packet0360Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_pairs02 : sliceAll (List.range w150D6Packet0360Packet.geometry.faces.length) w150D6Packet0360Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_pairs03 : sliceAll (List.range w150D6Packet0360Packet.geometry.faces.length) w150D6Packet0360Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_pairs04 : sliceAll (List.range w150D6Packet0360Packet.geometry.faces.length) w150D6Packet0360Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_pairs05 : sliceAll (List.range w150D6Packet0360Packet.geometry.faces.length) w150D6Packet0360Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_pairs_all : sliceLedger (List.range w150D6Packet0360Packet.geometry.faces.length) w150D6Packet0360Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0360_pairs01, w150D6Packet0360_pairs02, w150D6Packet0360_pairs03, w150D6Packet0360_pairs04, w150D6Packet0360_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_volumes01 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_volumes02 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_volumes03 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_volumes04 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_volumes05 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_volumes06 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_volumes07 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_volumes_all : sliceLedger (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0360_volumes01, w150D6Packet0360_volumes02, w150D6Packet0360_volumes03, w150D6Packet0360_volumes04, w150D6Packet0360_volumes05, w150D6Packet0360_volumes06, w150D6Packet0360_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0360 : List (ChamberPacket 5) := [w150D6Packet0360Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_checked : w150D6Packet0360.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0360_misc w150D6Packet0360_vertices_all_standard w150D6Packet0360_planes_all w150D6Packet0360_pairs_all w150D6Packet0360_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0360_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0360) 32651735040000000000000 635592117600 = true := by decide +kernel

end Goldbach.DS7.Finite

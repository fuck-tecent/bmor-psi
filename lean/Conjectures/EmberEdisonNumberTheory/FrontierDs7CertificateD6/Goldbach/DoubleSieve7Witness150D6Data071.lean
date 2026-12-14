import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data033
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data034

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data071 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0309Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8170, 8258, 9758, 9846, 10768, 10800], 16⟩, [⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 6, 5, 7], ![0, 8, 6, 9, 10, 11], ![0, 8, 6, 5, 7, 11], ![0, 8, 6, 5, 10, 11], ![0, 8, 12, 9, 10, 11], ![0, 13, 14, 15, 4, 5], ![0, 13, 14, 15, 5, 10], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 6, 5, 10], ![0, 13, 14, 6, 9, 10], ![0, 13, 6, 9, 10, 11], ![0, 13, 6, 5, 7, 11], ![0, 13, 6, 5, 10, 11], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 6, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 8, 9, 10, 17], [1, 11, 12, 13, 18]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [0, 1, 8, 9, 10, 11, 12, 13, 17, 18], [2, 14, 15, 16, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨44, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨79884, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨0, 88⟩, ⟨2, 0⟩], ⟨0, 45468⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 86⟩, ⟨0, 129⟩, ⟨4, 0⟩, ⟨0, 86⟩], ⟨0, 200148⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨105948, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩], ⟨83640, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 46⟩], ⟨0, 31104⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 44⟩, ⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 91⟩], ⟨0, 162684⟩⟩, [8, 9, 10, 11, 12, 13], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨31, 0⟩], ⟨37944, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 7⟩], ⟨3852, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 22⟩, ⟨0, 21⟩], ⟨0, 62064⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨2, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨28584, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨44, 0⟩, ⟨87, 0⟩], ⟨154368, 0⟩⟩, [15], [16]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 10, 10, 0, 0, 1, 1, 1, 11, 11, 11], [10, 10, 0, 0, 1, 1, 1, 11, 11, 11], [0, 12, 12, 1, 1, 1, 11, 11, 11], [12, 12, 1, 1, 1, 11, 11, 11], [13, 1, 1, 1, 11, 11, 11], [1, 1, 1, 11, 11, 11], [14, 14, 15, 15, 15], [16, 15, 15, 15], [15, 15, 15], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨3, by decide⟩],
    161390602950985728260060282036118072661325749482140204509729926399582937987307163063829933406291391474064899643828862976⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_misc : w150D6Packet0309Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_vertices01 : sliceAll w150D6Packet0309Packet.geometry.vertices (fastVertexTest w150D6Packet0309Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_vertices02 : sliceAll w150D6Packet0309Packet.geometry.vertices (fastVertexTest w150D6Packet0309Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_vertices03 : sliceAll w150D6Packet0309Packet.geometry.vertices (fastVertexTest w150D6Packet0309Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_vertices04 : sliceAll w150D6Packet0309Packet.geometry.vertices (fastVertexTest w150D6Packet0309Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_vertices_all : sliceLedger w150D6Packet0309Packet.geometry.vertices (fastVertexTest w150D6Packet0309Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0309_vertices01, w150D6Packet0309_vertices02, w150D6Packet0309_vertices03, w150D6Packet0309_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_vertices_all_standard : sliceLedger w150D6Packet0309Packet.geometry.vertices (w150D6Packet0309Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0309_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_planes01 : sliceAll w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_planes02 : sliceAll w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_planes03 : sliceAll w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_planes04 : sliceAll w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_planes05 : sliceAll w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_planes06 : sliceAll w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 15 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_planes_all : sliceLedger w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0309_planes01, w150D6Packet0309_planes02, w150D6Packet0309_planes03, w150D6Packet0309_planes04, w150D6Packet0309_planes05, w150D6Packet0309_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_pairs01 : sliceAll (List.range w150D6Packet0309Packet.geometry.faces.length) w150D6Packet0309Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_pairs02 : sliceAll (List.range w150D6Packet0309Packet.geometry.faces.length) w150D6Packet0309Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_pairs03 : sliceAll (List.range w150D6Packet0309Packet.geometry.faces.length) w150D6Packet0309Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_pairs04 : sliceAll (List.range w150D6Packet0309Packet.geometry.faces.length) w150D6Packet0309Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_pairs05 : sliceAll (List.range w150D6Packet0309Packet.geometry.faces.length) w150D6Packet0309Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_pairs_all : sliceLedger (List.range w150D6Packet0309Packet.geometry.faces.length) w150D6Packet0309Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0309_pairs01, w150D6Packet0309_pairs02, w150D6Packet0309_pairs03, w150D6Packet0309_pairs04, w150D6Packet0309_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_volumes01 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_volumes02 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_volumes03 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_volumes04 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_volumes05 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_volumes06 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_volumes07 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_volumes_all : sliceLedger (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0309_volumes01, w150D6Packet0309_volumes02, w150D6Packet0309_volumes03, w150D6Packet0309_volumes04, w150D6Packet0309_volumes05, w150D6Packet0309_volumes06, w150D6Packet0309_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0309 : List (ChamberPacket 5) := [w150D6Packet0309Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_checked : w150D6Packet0309.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0309_misc w150D6Packet0309_vertices_all_standard w150D6Packet0309_planes_all w150D6Packet0309_pairs_all w150D6Packet0309_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0309_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0309) 32651735040000000000000 462412800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0310Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9236, 9292, 10908, 11100, 12120, 12144], 18⟩, [⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 9, 5, 10], ![0, 1, 8, 4, 5, 10], ![0, 1, 8, 4, 11, 10], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 4, 11, 10], ![0, 1, 3, 12, 11, 10], ![0, 13, 14, 9, 7, 5], ![0, 13, 14, 9, 5, 10], ![0, 13, 14, 15, 9, 10], ![0, 13, 8, 6, 4, 5], ![0, 13, 8, 6, 7, 5], ![0, 13, 8, 9, 7, 5], ![0, 13, 8, 9, 5, 10], ![0, 13, 8, 4, 5, 10], ![0, 13, 8, 4, 11, 10], ![0, 13, 16, 8, 9, 10], ![0, 13, 16, 8, 11, 10], ![0, 13, 16, 15, 9, 10], ![0, 17, 1, 8, 9, 10], ![0, 17, 1, 8, 11, 10], ![0, 17, 1, 12, 11, 10], ![0, 17, 16, 8, 9, 10], ![0, 17, 16, 8, 11, 10], ![0, 17, 16, 15, 9, 10]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 31⟩, ⟨0, 46⟩, ⟨0, 45⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 105696⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨24720, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 7200⟩⟩, [1, 3, 15], [2, 4, 16]⟩,
      ⟨⟨![⟨0, 31⟩, ⟨0, 46⟩, ⟨0, 45⟩, ⟨0, 30⟩, ⟨0, 77⟩], ⟨0, 137280⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨49, 0⟩, ⟨4, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨63840, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [3, 4, 5, 6, 7, 8, 24, 25], [9, 10, 11, 26]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨30, 0⟩, ⟨26, 0⟩], ⟨49440, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7200, 0⟩⟩, [5, 6, 17, 18, 21, 24, 27], [7, 8, 19, 20, 22, 25, 28]⟩,
      ⟨⟨![⟨71, 0⟩, ⟨135, 0⟩, ⟨90, 0⟩, ⟨120, 0⟩, ⟨206, 0⟩], ⟨373440, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨27, 0⟩, ⟨42, 0⟩, ⟨28, 0⟩, ⟨43, 0⟩, ⟨86, 0⟩], ⟨136944, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨27, 0⟩, ⟨42, 0⟩, ⟨28, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩], ⟨106704, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨8316, 0⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨41, 0⟩, ⟨82, 0⟩], ⟨144252, 0⟩⟩, [12, 13, 14], [21, 22, 23]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨115356, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 96⟩, ⟨0, 143⟩, ⟨0, 141⟩, ⟨0, 94⟩, ⟨0, 188⟩], ⟨0, 393084⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 69084⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 69084⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨84, 0⟩, ⟨39, 0⟩, ⟨86, 0⟩, ⟨172, 0⟩], ⟨254916, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [21, 22, 27, 28], [23, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [11, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [12, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [14, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18], [15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18], [16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18], [5, 19, 19, 20, 20, 21, 21, 21, 18, 18, 18, 18, 18, 18], [19, 19, 20, 20, 21, 21, 21, 18, 18, 18, 18, 18, 18], [22, 10, 10, 21, 21, 21, 18, 18, 18, 18, 18, 18], [10, 10, 21, 21, 21, 18, 18, 18, 18, 18, 18], [23, 21, 21, 21, 18, 18, 18, 18, 18, 18], [21, 21, 21, 18, 18, 18, 18, 18, 18], [10, 24, 18, 18, 18, 18, 18, 18], [24, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18], [10, 8, 3, 3, 3], [8, 3, 3, 3], [3, 3, 3], [10, 24], [24], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨0, by decide⟩],
    161390602950985728260060282036118072661325749482140204509729926399582937986593539217476953624218573517868827262725390336⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_misc : w150D6Packet0310Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_vertices01 : sliceAll w150D6Packet0310Packet.geometry.vertices (fastVertexTest w150D6Packet0310Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_vertices02 : sliceAll w150D6Packet0310Packet.geometry.vertices (fastVertexTest w150D6Packet0310Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_vertices03 : sliceAll w150D6Packet0310Packet.geometry.vertices (fastVertexTest w150D6Packet0310Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_vertices04 : sliceAll w150D6Packet0310Packet.geometry.vertices (fastVertexTest w150D6Packet0310Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_vertices05 : sliceAll w150D6Packet0310Packet.geometry.vertices (fastVertexTest w150D6Packet0310Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_vertices_all : sliceLedger w150D6Packet0310Packet.geometry.vertices (fastVertexTest w150D6Packet0310Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0310_vertices01, w150D6Packet0310_vertices02, w150D6Packet0310_vertices03, w150D6Packet0310_vertices04, w150D6Packet0310_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_vertices_all_standard : sliceLedger w150D6Packet0310Packet.geometry.vertices (w150D6Packet0310Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0310_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_planes01 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_planes02 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_planes03 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_planes04 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_planes05 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_planes06 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_planes07 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_planes08 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_planes09 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_planes_all : sliceLedger w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0310_planes01, w150D6Packet0310_planes02, w150D6Packet0310_planes03, w150D6Packet0310_planes04, w150D6Packet0310_planes05, w150D6Packet0310_planes06, w150D6Packet0310_planes07, w150D6Packet0310_planes08, w150D6Packet0310_planes09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_pairs01 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_pairs02 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_pairs03 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_pairs04 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_pairs05 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_pairs06 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_pairs07 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_pairs08 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_pairs_all : sliceLedger (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0310_pairs01, w150D6Packet0310_pairs02, w150D6Packet0310_pairs03, w150D6Packet0310_pairs04, w150D6Packet0310_pairs05, w150D6Packet0310_pairs06, w150D6Packet0310_pairs07, w150D6Packet0310_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_volumes01 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_volumes02 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_volumes03 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_volumes04 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_volumes05 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_volumes06 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_volumes07 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_volumes08 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_volumes09 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_volumes10 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_volumes_all : sliceLedger (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0310_volumes01, w150D6Packet0310_volumes02, w150D6Packet0310_volumes03, w150D6Packet0310_volumes04, w150D6Packet0310_volumes05, w150D6Packet0310_volumes06, w150D6Packet0310_volumes07, w150D6Packet0310_volumes08, w150D6Packet0310_volumes09, w150D6Packet0310_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0310 : List (ChamberPacket 5) := [w150D6Packet0310Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_checked : w150D6Packet0310.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0310_misc w150D6Packet0310_vertices_all_standard w150D6Packet0310_planes_all w150D6Packet0310_pairs_all w150D6Packet0310_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0310_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0310) 32651735040000000000000 1643673600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0311 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5118, 5126, 6134, 6142, 6728, 6752], 10⟩, [⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![558, 558, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨91, 0⟩, ⟨0, 0⟩, ⟨92, 0⟩, ⟨92, 0⟩], ⟨164484, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨46, 0⟩, ⟨0, 45⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨0, 46⟩, ⟨45, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072661325749482140204509729926399582937987351764554226992117273262454151393373434413056⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0311_fast : w150D6Packet0311.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0311_checked : w150D6Packet0311.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0311_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0311_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0311) 32651735040000000000000 26380800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0312 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6660, 6760, 6788, 6816, 8080, 8096], 12⟩, [⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 7, 5, 9], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 8, 3, 5], ![0, 10, 1, 8, 5, 9], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [1, 1, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨15, by decide⟩],
    161390602950985728260060282036118072661325749481256780977340734234791286313932429144110355050522602188665725364908064768⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0312_fast : w150D6Packet0312.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0312_checked : w150D6Packet0312.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0312_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0312_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0312) 32651735040000000000000 30182400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0313 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6690, 6738, 6774, 6822, 8076, 8100], 12⟩, [⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 7, 5, 9], ![0, 10, 8, 2, 3, 5], ![0, 10, 8, 2, 7, 5], ![0, 10, 8, 7, 5, 9], ![0, 10, 11, 7, 5, 9]], [
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [1, 3, 6], [2, 4, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [3, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨25, by decide⟩],
    161390602950985728260060282036118072661325749481256780977340734234791289236935703805916191457853581995004096543182553088⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0313_fast : w150D6Packet0313.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0313_checked : w150D6Packet0313.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0313_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0313_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0313) 32651735040000000000000 11750400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0314 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6696, 6724, 6752, 6852, 8080, 8096], 12⟩, [⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 4, 9, 5], ![0, 10, 11, 4, 9, 5], ![0, 10, 8, 3, 4, 5], ![0, 10, 8, 3, 6, 5], ![0, 10, 8, 4, 9, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7200, 0⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3486⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4158⟩⟩, [3, 4, 7, 8], [5, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨8316, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨35, by decide⟩],
    161390602950985728260060282036118072661325749481256780977340734234791289236222079959563211675780764038808024162079080448⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0314_fast : w150D6Packet0314.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0314_checked : w150D6Packet0314.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0314_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0314_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0314) 32651735040000000000000 30182400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0315 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5598, 5606, 5654, 5662, 6728, 6752], 10⟩, [⟨![558, 558, 568, 568, 672, 676], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 4, 8, 9], ![0, 6, 7, 4, 5, 9], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨9000, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨40, by decide⟩],
    161390602950985728260060282036118072661325749481256780977340734234791289236980305296313250168835452975090590272788103168⟩,
  ⟨⟨⟨![3373, 3377, 3379, 3383, 4036, 4052], 6⟩, [⟨![563, 563, 563, 563, 672, 676], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨41, by decide⟩],
    161390602950985728260060282036118072661325749481256780977340734234791289236980479520884464652221429369436029026071216128⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0315_fast : w150D6Packet0315.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0315_checked : w150D6Packet0315.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0315_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0315_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0315) 32651735040000000000000 1324800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0316 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5096, 5240, 5312, 5800, 6740, 7812], 10⟩, [⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 8, 9, 5], ![0, 6, 3, 8, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 33⟩], ⟨0, 16020⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨11, 0⟩], ⟨3108, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 10⟩, ⟨0, 6⟩, ⟨33, 0⟩], ⟨9324, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 2⟩, ⟨0, 10⟩, ⟨0, 6⟩, ⟨33, 0⟩], ⟨9324, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨46, by decide⟩],
    161390602950985728260060282036118072660851465084627830721968389372934453053063839249975672381514388792892948011127144448⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0316_fast : w150D6Packet0316.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0316_checked : w150D6Packet0316.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0316_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0316_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0316) 32651735040000000000000 6811840800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0317Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9284, 9612, 9776, 10080, 12132, 13916], 18⟩, [⟨![1071, 1071, 1071, 1071, 1344, 1572], 2⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![1069, 1069, 1069, 1069, 1352, 1572], 2⟩, ⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![511, 511, 558, 558, 676, 786], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![513, 513, 558, 558, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 10, 3, 6, 4, 5], ![0, 10, 3, 6, 7, 5], ![0, 10, 3, 8, 6, 7], ![0, 10, 13, 8, 6, 7], ![0, 10, 13, 14, 6, 7], ![0, 10, 13, 14, 15, 7], ![0, 10, 14, 6, 4, 5], ![0, 10, 14, 6, 7, 5], ![0, 10, 14, 11, 4, 5], ![0, 10, 14, 11, 12, 5], ![0, 10, 14, 15, 7, 5], ![0, 10, 14, 15, 12, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 33⟩], ⟨0, 9324⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨69, 0⟩], ⟨59220, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨72828, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 33⟩], ⟨0, 9324⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩], ⟨0, 3108⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨157, 0⟩, ⟨63, 0⟩, ⟨102, 0⟩], ⟨287028, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [6, 16], [7, 17]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 30⟩, ⟨44, 0⟩, ⟨44, 0⟩, ⟨0, 495⟩], ⟨0, 285516⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨0, 16⟩, ⟨44, 0⟩, ⟨0, 495⟩], ⟨0, 285516⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨0, 765⟩], ⟨0, 441252⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 120⟩, ⟨0, 120⟩, ⟨961, 0⟩, ⟨0, 449⟩, ⟨0, 1530⟩], ⟨0, 882504⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨25956, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨78, 0⟩, ⟨0, 110⟩, ⟨266, 0⟩, ⟨78, 0⟩, ⟨0, 1755⟩], ⟨0, 1012284⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨39, 0⟩, ⟨0, 55⟩, ⟨180, 0⟩], ⟨103824, 0⟩⟩, [14, 15, 18], [16, 17, 19]⟩,
      ⟨⟨![⟨68, 0⟩, ⟨0, 308⟩, ⟨961, 0⟩, ⟨0, 449⟩, ⟨0, 1530⟩], ⟨0, 882504⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12], [10, 11, 11, 11, 12, 12, 12, 12, 12, 12], [11, 11, 11, 12, 12, 12, 12, 12, 12], [13, 13, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [16, 17, 17, 18, 18], [17, 17, 18, 18], [8, 19, 19], [19, 19], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0515 w150MassD6Chunk0515_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072660851465084627823981981722585274504386310067495068003972228283157749827735241359360⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_misc : w150D6Packet0317Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_vertices01 : sliceAll w150D6Packet0317Packet.geometry.vertices (fastVertexTest w150D6Packet0317Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_vertices02 : sliceAll w150D6Packet0317Packet.geometry.vertices (fastVertexTest w150D6Packet0317Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_vertices03 : sliceAll w150D6Packet0317Packet.geometry.vertices (fastVertexTest w150D6Packet0317Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_vertices04 : sliceAll w150D6Packet0317Packet.geometry.vertices (fastVertexTest w150D6Packet0317Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_vertices_all : sliceLedger w150D6Packet0317Packet.geometry.vertices (fastVertexTest w150D6Packet0317Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0317_vertices01, w150D6Packet0317_vertices02, w150D6Packet0317_vertices03, w150D6Packet0317_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_vertices_all_standard : sliceLedger w150D6Packet0317Packet.geometry.vertices (w150D6Packet0317Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0317_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_planes01 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_planes02 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_planes03 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_planes04 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_planes05 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_planes06 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_planes07 : sliceAll w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_planes_all : sliceLedger w150D6Packet0317Packet.geometry.planes (fun G => G.check w150D6Packet0317Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0317_planes01, w150D6Packet0317_planes02, w150D6Packet0317_planes03, w150D6Packet0317_planes04, w150D6Packet0317_planes05, w150D6Packet0317_planes06, w150D6Packet0317_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_pairs01 : sliceAll (List.range w150D6Packet0317Packet.geometry.faces.length) w150D6Packet0317Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_pairs02 : sliceAll (List.range w150D6Packet0317Packet.geometry.faces.length) w150D6Packet0317Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_pairs03 : sliceAll (List.range w150D6Packet0317Packet.geometry.faces.length) w150D6Packet0317Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_pairs04 : sliceAll (List.range w150D6Packet0317Packet.geometry.faces.length) w150D6Packet0317Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_pairs05 : sliceAll (List.range w150D6Packet0317Packet.geometry.faces.length) w150D6Packet0317Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_pairs_all : sliceLedger (List.range w150D6Packet0317Packet.geometry.faces.length) w150D6Packet0317Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0317_pairs01, w150D6Packet0317_pairs02, w150D6Packet0317_pairs03, w150D6Packet0317_pairs04, w150D6Packet0317_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_volumes01 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_volumes02 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_volumes03 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_volumes04 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_volumes05 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_volumes06 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_volumes07 : sliceAll (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_volumes_all : sliceLedger (List.finRange w150D6Packet0317Packet.masses.length) (w150D6Packet0317Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0317_volumes01, w150D6Packet0317_volumes02, w150D6Packet0317_volumes03, w150D6Packet0317_volumes04, w150D6Packet0317_volumes05, w150D6Packet0317_volumes06, w150D6Packet0317_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0317 : List (ChamberPacket 5) := [w150D6Packet0317Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_checked : w150D6Packet0317.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0317_misc w150D6Packet0317_vertices_all_standard w150D6Packet0317_planes_all w150D6Packet0317_pairs_all w150D6Packet0317_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0317_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0317) 32651735040000000000000 73858546800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0318 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4652, 4836, 5956, 6140, 6740, 7676], 10⟩, [⟨![456, 456, 615, 615, 672, 786], 1⟩, ⟨![456, 456, 613, 613, 676, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 24132⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 24132⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 29760⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 29760⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨10, by decide⟩],
    161390602950985728260060282036118072660851465084627830722058377903412956508494014902575563003869655766199344557109280768⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0318_fast : w150D6Packet0318.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0318_checked : w150D6Packet0318.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0318_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0318_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0318) 32651735040000000000000 161340775200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0319Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8784, 9132, 10114, 10782, 12136, 13852], 18⟩, [⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 3, 6, 4, 5], ![0, 13, 3, 6, 7, 5], ![0, 13, 3, 8, 6, 7], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 6, 7, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨53724, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 37⟩], ⟨0, 12012⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨98, 0⟩, ⟨47, 0⟩, ⟨98, 0⟩], ⟨199248, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 27276⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 76524⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 76524⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 637⟩], ⟨0, 424788⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 637⟩], ⟨0, 353364⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36324⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨32676, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 43⟩], ⟨0, 33360⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 228⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36324⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨32904, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [11, 11, 11, 11, 11, 11, 12, 12, 12], [13, 14, 14, 15, 15, 16, 16, 16], [14, 14, 15, 15, 16, 16, 16], [8, 17, 17, 16, 16, 16], [17, 17, 16, 16, 16], [14, 16, 16, 16], [16, 16, 16], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨1, by decide⟩],
    161390602950985728260060282036118072660851465084627830721955533868580381130859329328665728597308234774597246915161620480⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_misc : w150D6Packet0319Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_vertices01 : sliceAll w150D6Packet0319Packet.geometry.vertices (fastVertexTest w150D6Packet0319Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_vertices02 : sliceAll w150D6Packet0319Packet.geometry.vertices (fastVertexTest w150D6Packet0319Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_vertices03 : sliceAll w150D6Packet0319Packet.geometry.vertices (fastVertexTest w150D6Packet0319Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_vertices04 : sliceAll w150D6Packet0319Packet.geometry.vertices (fastVertexTest w150D6Packet0319Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_vertices_all : sliceLedger w150D6Packet0319Packet.geometry.vertices (fastVertexTest w150D6Packet0319Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0319_vertices01, w150D6Packet0319_vertices02, w150D6Packet0319_vertices03, w150D6Packet0319_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_vertices_all_standard : sliceLedger w150D6Packet0319Packet.geometry.vertices (w150D6Packet0319Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0319_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_planes01 : sliceAll w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_planes02 : sliceAll w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_planes03 : sliceAll w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_planes04 : sliceAll w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_planes05 : sliceAll w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_planes06 : sliceAll w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_planes_all : sliceLedger w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0319_planes01, w150D6Packet0319_planes02, w150D6Packet0319_planes03, w150D6Packet0319_planes04, w150D6Packet0319_planes05, w150D6Packet0319_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_pairs01 : sliceAll (List.range w150D6Packet0319Packet.geometry.faces.length) w150D6Packet0319Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_pairs02 : sliceAll (List.range w150D6Packet0319Packet.geometry.faces.length) w150D6Packet0319Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_pairs03 : sliceAll (List.range w150D6Packet0319Packet.geometry.faces.length) w150D6Packet0319Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_pairs04 : sliceAll (List.range w150D6Packet0319Packet.geometry.faces.length) w150D6Packet0319Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_pairs05 : sliceAll (List.range w150D6Packet0319Packet.geometry.faces.length) w150D6Packet0319Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_pairs_all : sliceLedger (List.range w150D6Packet0319Packet.geometry.faces.length) w150D6Packet0319Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0319_pairs01, w150D6Packet0319_pairs02, w150D6Packet0319_pairs03, w150D6Packet0319_pairs04, w150D6Packet0319_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_volumes01 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_volumes02 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_volumes03 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_volumes04 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_volumes05 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_volumes06 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_volumes07 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_volumes_all : sliceLedger (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0319_volumes01, w150D6Packet0319_volumes02, w150D6Packet0319_volumes03, w150D6Packet0319_volumes04, w150D6Packet0319_volumes05, w150D6Packet0319_volumes06, w150D6Packet0319_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0319 : List (ChamberPacket 5) := [w150D6Packet0319Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_checked : w150D6Packet0319.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0319_misc w150D6Packet0319_vertices_all_standard w150D6Packet0319_planes_all w150D6Packet0319_pairs_all w150D6Packet0319_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0319_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0319) 32651735040000000000000 288611004000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0320Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9092, 9400, 9650, 10534, 12136, 13988], 18⟩, [⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 9, 3, 6, 4, 5], ![0, 9, 3, 6, 7, 5], ![0, 9, 3, 8, 6, 7], ![0, 9, 10, 8, 6, 7], ![0, 9, 10, 11, 6, 7], ![0, 9, 10, 11, 12, 7], ![0, 9, 11, 6, 4, 5], ![0, 9, 11, 6, 7, 5], ![0, 9, 11, 13, 4, 5], ![0, 9, 11, 13, 14, 5], ![0, 9, 11, 12, 7, 5], ![0, 9, 11, 12, 14, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 9, 3, 4, 5], ![0, 15, 9, 13, 4, 5], ![0, 15, 9, 13, 14, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 13512⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 37⟩], ⟨0, 12012⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨74, 0⟩, ⟨30, 0⟩, ⟨52, 0⟩, ⟨0, 0⟩, ⟨0, 429⟩], ⟨0, 208260⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨74, 0⟩, ⟨74, 0⟩, ⟨52, 0⟩, ⟨44, 0⟩, ⟨0, 429⟩], ⟨0, 159156⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨0, 33⟩], ⟨0, 28296⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 135⟩, ⟨0, 187⟩, ⟨0, 187⟩], ⟨0, 299472⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨33, 0⟩], ⟨16020, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨11, 0⟩], ⟨3108, 0⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨86, 0⟩, ⟨34, 0⟩, ⟨86, 0⟩, ⟨34, 0⟩, ⟨0, 473⟩], ⟨0, 191676⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨22, 0⟩], ⟨0, 8292⟩⟩, [10, 11, 14], [12, 13, 15]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 18⟩, ⟨0, 135⟩, ⟨0, 187⟩, ⟨0, 187⟩], ⟨0, 299472⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [12, 18], [13, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 33⟩], ⟨0, 16020⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨12, 0⟩], ⟨0, 23148⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [13, 14, 14, 15, 15, 9, 9, 9, 9], [14, 14, 15, 15, 9, 9, 9, 9], [16, 17, 17, 9, 9, 9, 9], [17, 17, 9, 9, 9, 9], [14, 9, 9, 9, 9], [9, 9, 9, 9], [18, 18, 18], [19, 19], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨21, by decide⟩],
    161390602950985728260060282036118072660851465084627830721955533868580381130859503553236943080694211168942685668444733440⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_misc : w150D6Packet0320Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_vertices01 : sliceAll w150D6Packet0320Packet.geometry.vertices (fastVertexTest w150D6Packet0320Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_vertices02 : sliceAll w150D6Packet0320Packet.geometry.vertices (fastVertexTest w150D6Packet0320Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_vertices03 : sliceAll w150D6Packet0320Packet.geometry.vertices (fastVertexTest w150D6Packet0320Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_vertices04 : sliceAll w150D6Packet0320Packet.geometry.vertices (fastVertexTest w150D6Packet0320Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_vertices_all : sliceLedger w150D6Packet0320Packet.geometry.vertices (fastVertexTest w150D6Packet0320Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0320_vertices01, w150D6Packet0320_vertices02, w150D6Packet0320_vertices03, w150D6Packet0320_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_vertices_all_standard : sliceLedger w150D6Packet0320Packet.geometry.vertices (w150D6Packet0320Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0320_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_planes01 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_planes02 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_planes03 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_planes04 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_planes05 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_planes06 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_planes07 : sliceAll w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_planes_all : sliceLedger w150D6Packet0320Packet.geometry.planes (fun G => G.check w150D6Packet0320Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0320_planes01, w150D6Packet0320_planes02, w150D6Packet0320_planes03, w150D6Packet0320_planes04, w150D6Packet0320_planes05, w150D6Packet0320_planes06, w150D6Packet0320_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_pairs01 : sliceAll (List.range w150D6Packet0320Packet.geometry.faces.length) w150D6Packet0320Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_pairs02 : sliceAll (List.range w150D6Packet0320Packet.geometry.faces.length) w150D6Packet0320Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_pairs03 : sliceAll (List.range w150D6Packet0320Packet.geometry.faces.length) w150D6Packet0320Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_pairs04 : sliceAll (List.range w150D6Packet0320Packet.geometry.faces.length) w150D6Packet0320Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_pairs05 : sliceAll (List.range w150D6Packet0320Packet.geometry.faces.length) w150D6Packet0320Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_pairs_all : sliceLedger (List.range w150D6Packet0320Packet.geometry.faces.length) w150D6Packet0320Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0320_pairs01, w150D6Packet0320_pairs02, w150D6Packet0320_pairs03, w150D6Packet0320_pairs04, w150D6Packet0320_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_volumes01 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_volumes02 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_volumes03 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_volumes04 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_volumes05 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_volumes06 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_volumes07 : sliceAll (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_volumes_all : sliceLedger (List.finRange w150D6Packet0320Packet.masses.length) (w150D6Packet0320Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0320_volumes01, w150D6Packet0320_volumes02, w150D6Packet0320_volumes03, w150D6Packet0320_volumes04, w150D6Packet0320_volumes05, w150D6Packet0320_volumes06, w150D6Packet0320_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0320 : List (ChamberPacket 5) := [w150D6Packet0320Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_checked : w150D6Packet0320.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0320_misc w150D6Packet0320_vertices_all_standard w150D6Packet0320_planes_all w150D6Packet0320_pairs_all w150D6Packet0320_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0320_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0320) 32651735040000000000000 13635024000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0321Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9900, 10432, 11322, 11622, 13484, 15240], 20⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![507, 507, 564, 564, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 3, 8, 9, 10], ![0, 1, 3, 8, 11, 10], ![0, 1, 3, 4, 9, 10], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 6, 11, 10], ![0, 1, 3, 6, 5, 10], ![0, 1, 12, 7, 6, 5], ![0, 1, 12, 6, 11, 10], ![0, 1, 12, 6, 5, 10], ![0, 13, 1, 8, 9, 10], ![0, 13, 1, 8, 11, 10], ![0, 13, 1, 12, 11, 10], ![0, 13, 14, 8, 9, 10], ![0, 13, 14, 8, 11, 10], ![0, 13, 14, 15, 9, 10], ![0, 16, 3, 8, 9, 10], ![0, 16, 3, 8, 11, 10], ![0, 16, 3, 4, 9, 10], ![0, 16, 3, 4, 5, 10], ![0, 16, 3, 6, 11, 10], ![0, 16, 3, 6, 5, 10], ![0, 16, 14, 8, 9, 10], ![0, 16, 14, 8, 11, 10], ![0, 16, 14, 15, 9, 10], ![0, 16, 17, 4, 9, 10], ![0, 16, 17, 4, 5, 10], ![0, 16, 17, 15, 9, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨735, 0⟩], ⟨442296, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨29784, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 63048⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [3, 12, 15, 18, 24], [4, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 735⟩], ⟨0, 513720⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨0, 359⟩, ⟨393, 0⟩, ⟨0, 735⟩], ⟨0, 442296⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨64, 0⟩, ⟨64, 0⟩, ⟨0, 671⟩, ⟨833, 0⟩, ⟨833, 0⟩], ⟨725064, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 544⟩, ⟨2464, 0⟩, ⟨0, 10065⟩, ⟨12495, 0⟩, ⟨12495, 0⟩], ⟨10875960, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨1376, 0⟩, ⟨0, 1632⟩, ⟨731, 0⟩, ⟨0, 2277⟩, ⟨0, 31605⟩], ⟨0, 22375656⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨13, 0⟩, ⟨0, 51⟩, ⟨637, 0⟩], ⟨373800, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨0, 32⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 637⟩], ⟨0, 445224⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 156696⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 36048⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 102⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 156696⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 36048⟩⟩, [18, 19, 24, 25, 26], [20, 21, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [18, 19, 20, 27], [21, 22, 23, 28]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 1800⟩⟩, [18, 19, 20, 21, 22, 23, 27, 28], [24, 25, 26, 29]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 63048⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨15888, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 43⟩], ⟨0, 33360⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 10, 10, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [6, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [6, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21], [18, 18, 19, 19, 20, 20, 20, 21, 21, 21], [19, 22, 22, 20, 20, 20, 21, 21, 21], [22, 22, 20, 20, 20, 21, 21, 21], [23, 20, 20, 20, 21, 21, 21], [20, 20, 20, 21, 21, 21], [6, 17, 18, 18, 18], [17, 18, 18, 18], [18, 18, 18], [19, 20], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0520 w150MassD6Chunk0520_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0520 w150MassD6Chunk0520_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0520 w150MassD6Chunk0520_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0520 w150MassD6Chunk0520_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0520 w150MassD6Chunk0520_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0521 w150MassD6Chunk0521_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0521 w150MassD6Chunk0521_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0521 w150MassD6Chunk0521_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0521 w150MassD6Chunk0521_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0521 w150MassD6Chunk0521_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0522 w150MassD6Chunk0522_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0522 w150MassD6Chunk0522_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0522 w150MassD6Chunk0522_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0522 w150MassD6Chunk0522_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0522 w150MassD6Chunk0522_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0524 w150MassD6Chunk0524_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0524 w150MassD6Chunk0524_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0524 w150MassD6Chunk0524_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0524 w150MassD6Chunk0524_checked ⟨3, by decide⟩],
    161390602950985728260060282036118072660851465084627823981968867080920432464105557573758060188022129139454126639275835392⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_misc : w150D6Packet0321Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_vertices01 : sliceAll w150D6Packet0321Packet.geometry.vertices (fastVertexTest w150D6Packet0321Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_vertices02 : sliceAll w150D6Packet0321Packet.geometry.vertices (fastVertexTest w150D6Packet0321Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_vertices03 : sliceAll w150D6Packet0321Packet.geometry.vertices (fastVertexTest w150D6Packet0321Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_vertices04 : sliceAll w150D6Packet0321Packet.geometry.vertices (fastVertexTest w150D6Packet0321Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_vertices05 : sliceAll w150D6Packet0321Packet.geometry.vertices (fastVertexTest w150D6Packet0321Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_vertices_all : sliceLedger w150D6Packet0321Packet.geometry.vertices (fastVertexTest w150D6Packet0321Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0321_vertices01, w150D6Packet0321_vertices02, w150D6Packet0321_vertices03, w150D6Packet0321_vertices04, w150D6Packet0321_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_vertices_all_standard : sliceLedger w150D6Packet0321Packet.geometry.vertices (w150D6Packet0321Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0321_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_planes01 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_planes02 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_planes03 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_planes04 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_planes05 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_planes06 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_planes07 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_planes08 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_planes_all : sliceLedger w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0321_planes01, w150D6Packet0321_planes02, w150D6Packet0321_planes03, w150D6Packet0321_planes04, w150D6Packet0321_planes05, w150D6Packet0321_planes06, w150D6Packet0321_planes07, w150D6Packet0321_planes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_pairs01 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_pairs02 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_pairs03 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_pairs04 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_pairs05 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_pairs06 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_pairs07 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_pairs08 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_pairs_all : sliceLedger (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0321_pairs01, w150D6Packet0321_pairs02, w150D6Packet0321_pairs03, w150D6Packet0321_pairs04, w150D6Packet0321_pairs05, w150D6Packet0321_pairs06, w150D6Packet0321_pairs07, w150D6Packet0321_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_volumes01 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_volumes02 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_volumes03 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_volumes04 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_volumes05 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_volumes06 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_volumes07 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_volumes08 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_volumes09 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_volumes10 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_volumes_all : sliceLedger (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0321_volumes01, w150D6Packet0321_volumes02, w150D6Packet0321_volumes03, w150D6Packet0321_volumes04, w150D6Packet0321_volumes05, w150D6Packet0321_volumes06, w150D6Packet0321_volumes07, w150D6Packet0321_volumes08, w150D6Packet0321_volumes09, w150D6Packet0321_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0321 : List (ChamberPacket 5) := [w150D6Packet0321Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_checked : w150D6Packet0321.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0321_misc w150D6Packet0321_vertices_all_standard w150D6Packet0321_planes_all w150D6Packet0321_pairs_all w150D6Packet0321_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0321_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0321) 32651735040000000000000 265221628800 = true := by decide +kernel

end Goldbach.DS7.Finite

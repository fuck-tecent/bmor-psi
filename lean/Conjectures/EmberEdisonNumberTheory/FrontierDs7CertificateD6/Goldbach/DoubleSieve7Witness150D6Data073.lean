import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data034
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data035

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data073 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0329Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9500, 11114, 11874, 12254, 13480, 13778], 20⟩, [⟨![1368, 1792, 1792, 1792, 2028, 2028], 3⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![1368, 1796, 1796, 1796, 2016, 2028], 3⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 5], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 2, 7, 6], ![0, 9, 1, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 12, 3], ![0, 9, 10, 11, 3, 4], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 4, 6, 5], ![0, 13, 2, 4, 7, 6], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 12, 3], ![0, 13, 10, 11, 3, 4], ![0, 13, 14, 15, 2, 3], ![0, 13, 14, 15, 12, 3], ![0, 13, 14, 2, 3, 4], ![0, 13, 14, 2, 4, 7], ![0, 13, 14, 11, 12, 3], ![0, 13, 14, 11, 3, 4]], [
      ⟨⟨![⟨0, 106⟩, ⟨0, 147⟩, ⟨0, 147⟩, ⟨0, 0⟩, ⟨2450, 0⟩], ⟨1432248, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 53⟩, ⟨1225, 0⟩], ⟨716124, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 50⟩], ⟨0, 30216⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩], ⟨143748, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 106⟩, ⟨0, 147⟩, ⟨0, 41⟩, ⟨0, 106⟩, ⟨2450, 0⟩], ⟨1432248, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨26, 0⟩, ⟨24, 0⟩], ⟨71088, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨47, 0⟩], ⟨34932, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩], ⟨71088, 0⟩⟩, [5, 11], [6, 7, 12, 13]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 35544⟩⟩, [6, 12, 18], [7, 13, 19]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 78852⟩⟩, [8, 16], [9, 10, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [8, 9, 10, 14, 16, 17], [11, 12, 13, 15, 18, 19]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨143748, 0⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨48, 0⟩], ⟨32448, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨47, 0⟩], ⟨34932, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 47⟩], ⟨0, 143748⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 47⟩], ⟨0, 34932⟩⟩, [14, 15], [18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 10, 10, 10, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11], [7, 7, 13, 13, 13, 13, 13, 13], [8, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [10, 14, 14, 15, 15], [14, 14, 15, 15], [9, 10, 10], [10, 10], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0550 w150MassD6Chunk0550_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0550 w150MassD6Chunk0550_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0550 w150MassD6Chunk0550_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0550 w150MassD6Chunk0550_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0550 w150MassD6Chunk0550_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0551 w150MassD6Chunk0551_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0551 w150MassD6Chunk0551_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0551 w150MassD6Chunk0551_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0551 w150MassD6Chunk0551_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0551 w150MassD6Chunk0551_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0552 w150MassD6Chunk0552_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0552 w150MassD6Chunk0552_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0552 w150MassD6Chunk0552_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0552 w150MassD6Chunk0552_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0552 w150MassD6Chunk0552_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0553 w150MassD6Chunk0553_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0553 w150MassD6Chunk0553_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0553 w150MassD6Chunk0553_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0553 w150MassD6Chunk0553_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0553 w150MassD6Chunk0553_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660851465084627608299104520761159660120627046899395074962588426297182253175816585216⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_misc : w150D6Packet0329Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_vertices01 : sliceAll w150D6Packet0329Packet.geometry.vertices (fastVertexTest w150D6Packet0329Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_vertices02 : sliceAll w150D6Packet0329Packet.geometry.vertices (fastVertexTest w150D6Packet0329Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_vertices03 : sliceAll w150D6Packet0329Packet.geometry.vertices (fastVertexTest w150D6Packet0329Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_vertices04 : sliceAll w150D6Packet0329Packet.geometry.vertices (fastVertexTest w150D6Packet0329Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_vertices_all : sliceLedger w150D6Packet0329Packet.geometry.vertices (fastVertexTest w150D6Packet0329Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0329_vertices01, w150D6Packet0329_vertices02, w150D6Packet0329_vertices03, w150D6Packet0329_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_vertices_all_standard : sliceLedger w150D6Packet0329Packet.geometry.vertices (w150D6Packet0329Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0329_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_planes01 : sliceAll w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_planes02 : sliceAll w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_planes03 : sliceAll w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_planes04 : sliceAll w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_planes05 : sliceAll w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_planes06 : sliceAll w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_planes_all : sliceLedger w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0329_planes01, w150D6Packet0329_planes02, w150D6Packet0329_planes03, w150D6Packet0329_planes04, w150D6Packet0329_planes05, w150D6Packet0329_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_pairs01 : sliceAll (List.range w150D6Packet0329Packet.geometry.faces.length) w150D6Packet0329Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_pairs02 : sliceAll (List.range w150D6Packet0329Packet.geometry.faces.length) w150D6Packet0329Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_pairs03 : sliceAll (List.range w150D6Packet0329Packet.geometry.faces.length) w150D6Packet0329Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_pairs04 : sliceAll (List.range w150D6Packet0329Packet.geometry.faces.length) w150D6Packet0329Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_pairs05 : sliceAll (List.range w150D6Packet0329Packet.geometry.faces.length) w150D6Packet0329Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_pairs_all : sliceLedger (List.range w150D6Packet0329Packet.geometry.faces.length) w150D6Packet0329Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0329_pairs01, w150D6Packet0329_pairs02, w150D6Packet0329_pairs03, w150D6Packet0329_pairs04, w150D6Packet0329_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_volumes01 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_volumes02 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_volumes03 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_volumes04 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_volumes05 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_volumes06 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_volumes07 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_volumes_all : sliceLedger (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0329_volumes01, w150D6Packet0329_volumes02, w150D6Packet0329_volumes03, w150D6Packet0329_volumes04, w150D6Packet0329_volumes05, w150D6Packet0329_volumes06, w150D6Packet0329_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0329 : List (ChamberPacket 5) := [w150D6Packet0329Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_checked : w150D6Packet0329.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0329_misc w150D6Packet0329_vertices_all_standard w150D6Packet0329_planes_all w150D6Packet0329_pairs_all w150D6Packet0329_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0329_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0329) 32651735040000000000000 695995795200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0330Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7674, 8590, 9346, 9804, 10784, 11402], 16⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 3, 6], ![0, 1, 8, 2, 4, 5], ![0, 9, 1, 7, 3, 6], ![0, 9, 10, 1, 7, 3], ![0, 9, 10, 11, 7, 3], ![0, 9, 10, 11, 12, 3], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 2, 7, 3], ![0, 10, 1, 8, 2, 4], ![0, 10, 13, 2, 3, 4], ![0, 10, 13, 2, 7, 3], ![0, 10, 13, 11, 7, 3], ![0, 10, 13, 11, 12, 3], ![0, 10, 13, 12, 3, 4], ![0, 10, 13, 12, 14, 4], ![0, 10, 15, 8, 2, 4], ![0, 10, 15, 13, 2, 4], ![0, 10, 15, 13, 14, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 48⟩], ⟨0, 30216⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 147⟩], ⟨0, 152232⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨24, 0⟩], ⟨15108, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨27984, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16944⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [6, 13], [7, 14]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨98, 0⟩, ⟨0, 0⟩, ⟨98, 0⟩, ⟨0, 2205⟩], ⟨0, 1328352⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 98⟩, ⟨2205, 0⟩], ⟨1328352, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨0, 765⟩, ⟨0, 705⟩, ⟨34, 0⟩, ⟨0, 765⟩], ⟨0, 1272096⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨90, 0⟩], ⟨3516, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨32, 0⟩, ⟨0, 720⟩], ⟨0, 451008⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 44928⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 765⟩, ⟨0, 705⟩, ⟨34, 0⟩, ⟨0, 765⟩], ⟨0, 1299456⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨28188, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨27072, 0⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨90, 0⟩], ⟨1692, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52860⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [11, 11, 11, 11, 11, 11, 12, 12, 12], [13, 14, 14, 15, 15, 16, 16, 16], [14, 14, 15, 15, 16, 16, 16], [8, 17, 17, 16, 16, 16], [17, 17, 16, 16, 16], [18, 16, 16, 16], [16, 16, 16], [19, 19], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0554 w150MassD6Chunk0554_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0554 w150MassD6Chunk0554_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0554 w150MassD6Chunk0554_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0554 w150MassD6Chunk0554_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0554 w150MassD6Chunk0554_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0555 w150MassD6Chunk0555_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0555 w150MassD6Chunk0555_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0555 w150MassD6Chunk0555_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0555 w150MassD6Chunk0555_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0555 w150MassD6Chunk0555_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0556 w150MassD6Chunk0556_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0556 w150MassD6Chunk0556_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0556 w150MassD6Chunk0556_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0556 w150MassD6Chunk0556_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0556 w150MassD6Chunk0556_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0557 w150MassD6Chunk0557_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0557 w150MassD6Chunk0557_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0557 w150MassD6Chunk0557_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0557 w150MassD6Chunk0557_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0557 w150MassD6Chunk0557_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660851465084627608299104520761159663043630321561200911369919406103520624354091073536⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_misc : w150D6Packet0330Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_vertices01 : sliceAll w150D6Packet0330Packet.geometry.vertices (fastVertexTest w150D6Packet0330Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_vertices02 : sliceAll w150D6Packet0330Packet.geometry.vertices (fastVertexTest w150D6Packet0330Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_vertices03 : sliceAll w150D6Packet0330Packet.geometry.vertices (fastVertexTest w150D6Packet0330Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_vertices04 : sliceAll w150D6Packet0330Packet.geometry.vertices (fastVertexTest w150D6Packet0330Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_vertices_all : sliceLedger w150D6Packet0330Packet.geometry.vertices (fastVertexTest w150D6Packet0330Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0330_vertices01, w150D6Packet0330_vertices02, w150D6Packet0330_vertices03, w150D6Packet0330_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_vertices_all_standard : sliceLedger w150D6Packet0330Packet.geometry.vertices (w150D6Packet0330Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0330_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_planes01 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_planes02 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_planes03 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_planes04 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_planes05 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_planes06 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_planes07 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_planes_all : sliceLedger w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0330_planes01, w150D6Packet0330_planes02, w150D6Packet0330_planes03, w150D6Packet0330_planes04, w150D6Packet0330_planes05, w150D6Packet0330_planes06, w150D6Packet0330_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_pairs01 : sliceAll (List.range w150D6Packet0330Packet.geometry.faces.length) w150D6Packet0330Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_pairs02 : sliceAll (List.range w150D6Packet0330Packet.geometry.faces.length) w150D6Packet0330Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_pairs03 : sliceAll (List.range w150D6Packet0330Packet.geometry.faces.length) w150D6Packet0330Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_pairs04 : sliceAll (List.range w150D6Packet0330Packet.geometry.faces.length) w150D6Packet0330Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_pairs05 : sliceAll (List.range w150D6Packet0330Packet.geometry.faces.length) w150D6Packet0330Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_pairs_all : sliceLedger (List.range w150D6Packet0330Packet.geometry.faces.length) w150D6Packet0330Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0330_pairs01, w150D6Packet0330_pairs02, w150D6Packet0330_pairs03, w150D6Packet0330_pairs04, w150D6Packet0330_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_volumes01 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_volumes02 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_volumes03 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_volumes04 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_volumes05 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_volumes06 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_volumes07 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_volumes_all : sliceLedger (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0330_volumes01, w150D6Packet0330_volumes02, w150D6Packet0330_volumes03, w150D6Packet0330_volumes04, w150D6Packet0330_volumes05, w150D6Packet0330_volumes06, w150D6Packet0330_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0330 : List (ChamberPacket 5) := [w150D6Packet0330Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_checked : w150D6Packet0330.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0330_misc w150D6Packet0330_vertices_all_standard w150D6Packet0330_planes_all w150D6Packet0330_pairs_all w150D6Packet0330_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0330_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0330) 32651735040000000000000 303139584000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0331Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10614, 11684, 12938, 12998, 14828, 16138], 22⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 1, 8, 3, 9, 4], ![0, 1, 8, 3, 10, 9], ![0, 1, 8, 7, 3, 4], ![0, 1, 3, 9, 4, 5], ![0, 1, 3, 9, 11, 5], ![0, 1, 3, 6, 11, 5], ![0, 1, 3, 6, 12, 11], ![0, 1, 3, 10, 9, 11], ![0, 1, 3, 10, 12, 11], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 3, 4], ![0, 13, 14, 15, 16, 2], ![0, 13, 15, 2, 3, 6], ![0, 13, 15, 2, 7, 3], ![0, 13, 15, 17, 2, 6], ![0, 13, 15, 17, 16, 2], ![0, 13, 15, 17, 3, 6], ![0, 18, 1, 3, 6, 12], ![0, 18, 1, 3, 10, 12], ![0, 18, 1, 2, 3, 6], ![0, 18, 1, 2, 7, 3], ![0, 18, 1, 8, 3, 10], ![0, 18, 1, 8, 7, 3], ![0, 18, 17, 1, 6, 12], ![0, 18, 17, 1, 2, 6], ![0, 18, 17, 19, 1, 2], ![0, 18, 17, 19, 16, 2], ![0, 18, 17, 20, 1, 12], ![0, 18, 17, 20, 19, 1], ![0, 18, 17, 3, 6, 12], ![0, 18, 17, 3, 10, 12], ![0, 18, 17, 20, 10, 12], ![0, 18, 15, 2, 3, 6], ![0, 18, 15, 2, 7, 3], ![0, 18, 15, 17, 2, 6], ![0, 18, 15, 17, 16, 2], ![0, 18, 15, 17, 3, 6], ![0, 21, 14, 15, 16, 2], ![0, 21, 18, 15, 16, 2], ![0, 21, 18, 19, 1, 2], ![0, 21, 18, 19, 16, 2]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52860⟩⟩, [0, 6, 7, 12], [1, 8, 9, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨17, 0⟩, ⟨47, 0⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 8340⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0, 1, 2, 8, 9], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 30⟩], ⟨0, 1188⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32628⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [41, 42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [3, 6, 7], [4, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨32, 0⟩], ⟨1416, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨158, 0⟩, ⟨0, 0⟩, ⟨0, 735⟩, ⟨833, 0⟩, ⟨0, 1470⟩], ⟨0, 851112⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 31788⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [12, 13, 14], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 49⟩], ⟨0, 34248⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 36048⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [41, 42, 43, 44]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨98, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨156696, 0⟩⟩, [15], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨98, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨110184, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 112008⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 55092⟩⟩, [16, 17], [20]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 113832⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨56916, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 15⟩], ⟨26952, 0⟩⟩, [21, 23, 24], [22, 25, 26]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨769, 0⟩], ⟨539208, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩], ⟨58968, 0⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 48456⟩⟩, [21, 22, 23, 24, 25, 26, 36, 37], [27, 28, 29, 30, 31, 32, 38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 17⟩], ⟨0, 29484⟩⟩, [21, 22, 23, 24, 25, 26], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 32⟩, ⟨0, 1⟩, ⟨0, 33⟩, ⟨15, 0⟩], ⟨0, 26952⟩⟩, [21, 22, 23, 24, 25, 26], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 63048⟩⟩, [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨1568, 0⟩, ⟨833, 0⟩, ⟨833, 0⟩, ⟨833, 0⟩], ⟨2345160, 0⟩⟩, [23, 36], [24, 37]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨32016, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨735, 0⟩], ⟨442296, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 1568⟩, ⟨0, 833⟩, ⟨0, 833⟩, ⟨0, 833⟩], ⟨0, 2403528⟩⟩, [27, 28, 38], [29, 30, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 49⟩], ⟨0, 69960⟩⟩, [27, 28], [31, 32]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [27, 28, 29, 30, 31, 32], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨32, 0⟩, ⟨33, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨69960, 0⟩⟩, [27, 28, 29, 30, 31, 32], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨359, 0⟩, ⟨0, 393⟩, ⟨735, 0⟩], ⟨442296, 0⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 735⟩], ⟨0, 442296⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 37944⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [33], [34]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 49⟩], ⟨0, 50988⟩⟩, [33, 34], [35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨49, 0⟩], ⟨32016, 0⟩⟩, [33, 34, 35], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨64, 0⟩, ⟨0, 1568⟩, ⟨0, 81⟩, ⟨0, 1585⟩, ⟨0, 833⟩], ⟨0, 2345160⟩⟩, [36, 37], [40]⟩,
      ⟨⟨![⟨64, 0⟩, ⟨1568, 0⟩, ⟨1585, 0⟩, ⟨81, 0⟩, ⟨833, 0⟩], ⟨2403528, 0⟩⟩, [38, 39], [40]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨1800, 0⟩⟩, [41], [42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 432⟩⟩, [42], [43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [43], [44]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [7, 8, 9, 9, 9, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [8, 9, 9, 9, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [9, 9, 9, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [10, 0, 0, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [0, 0, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [11, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [0, 13, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [13, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [18, 18, 18, 18, 18, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [19, 20, 20, 21, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [20, 20, 21, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [22, 23, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [23, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [24, 25, 25, 26, 26, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30], [25, 25, 26, 26, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30], [31, 24, 24, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30], [24, 24, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30], [32, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30], [27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30], [33, 34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 37, 37, 30, 30, 30, 30], [34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 37, 37, 30, 30, 30, 30], [38, 39, 39, 36, 36, 36, 37, 37, 37, 37, 37, 30, 30, 30, 30], [39, 39, 36, 36, 36, 37, 37, 37, 37, 37, 30, 30, 30, 30], [40, 36, 36, 36, 37, 37, 37, 37, 37, 30, 30, 30, 30], [36, 36, 36, 37, 37, 37, 37, 37, 30, 30, 30, 30], [41, 42, 43, 43, 43, 43, 43, 30, 30, 30, 30], [42, 43, 43, 43, 43, 43, 30, 30, 30, 30], [43, 43, 43, 43, 43, 30, 30, 30, 30], [31, 27, 27, 44, 30, 30, 30, 30], [27, 27, 44, 30, 30, 30, 30], [34, 45, 30, 30, 30, 30], [45, 30, 30, 30, 30], [30, 30, 30, 30], [46, 46, 46], [47, 47], [48], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0558 w150MassD6Chunk0558_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0558 w150MassD6Chunk0558_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0558 w150MassD6Chunk0558_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0558 w150MassD6Chunk0558_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0558 w150MassD6Chunk0558_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0559 w150MassD6Chunk0559_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0559 w150MassD6Chunk0559_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0559 w150MassD6Chunk0559_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0559 w150MassD6Chunk0559_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0559 w150MassD6Chunk0559_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0560 w150MassD6Chunk0560_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0560 w150MassD6Chunk0560_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0560 w150MassD6Chunk0560_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0560 w150MassD6Chunk0560_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0560 w150MassD6Chunk0560_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0561 w150MassD6Chunk0561_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0561 w150MassD6Chunk0561_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0561 w150MassD6Chunk0561_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0561 w150MassD6Chunk0561_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0561 w150MassD6Chunk0561_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0562 w150MassD6Chunk0562_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0562 w150MassD6Chunk0562_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0562 w150MassD6Chunk0562_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0562 w150MassD6Chunk0562_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0562 w150MassD6Chunk0562_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0563 w150MassD6Chunk0563_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0563 w150MassD6Chunk0563_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0563 w150MassD6Chunk0563_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0563 w150MassD6Chunk0563_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0563 w150MassD6Chunk0563_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0564 w150MassD6Chunk0564_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0564 w150MassD6Chunk0564_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0564 w150MassD6Chunk0564_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0564 w150MassD6Chunk0564_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0564 w150MassD6Chunk0564_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0565 w150MassD6Chunk0565_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0565 w150MassD6Chunk0565_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0565 w150MassD6Chunk0565_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0565 w150MassD6Chunk0565_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0565 w150MassD6Chunk0565_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660851465084627608299104520761159663043674923051597970080901277083607118083696623616⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_misc : w150D6Packet0331Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_vertices01 : sliceAll w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_vertices02 : sliceAll w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_vertices03 : sliceAll w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_vertices04 : sliceAll w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_vertices05 : sliceAll w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_vertices06 : sliceAll w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 20 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_vertices_all : sliceLedger w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0331_vertices01, w150D6Packet0331_vertices02, w150D6Packet0331_vertices03, w150D6Packet0331_vertices04, w150D6Packet0331_vertices05, w150D6Packet0331_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_vertices_all_standard : sliceLedger w150D6Packet0331Packet.geometry.vertices (w150D6Packet0331Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0331_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes01 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes02 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes03 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes04 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes05 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes06 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes07 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes08 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes09 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes10 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes11 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes12 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes13 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes14 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes15 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes16 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes17 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 48 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_planes_all : sliceLedger w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0331_planes01, w150D6Packet0331_planes02, w150D6Packet0331_planes03, w150D6Packet0331_planes04, w150D6Packet0331_planes05, w150D6Packet0331_planes06, w150D6Packet0331_planes07, w150D6Packet0331_planes08, w150D6Packet0331_planes09, w150D6Packet0331_planes10, w150D6Packet0331_planes11, w150D6Packet0331_planes12, w150D6Packet0331_planes13, w150D6Packet0331_planes14, w150D6Packet0331_planes15, w150D6Packet0331_planes16, w150D6Packet0331_planes17] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs01 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs02 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs03 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs04 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs05 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs06 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs07 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs08 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs09 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs10 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs11 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs12 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 44 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_pairs_all : sliceLedger (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0331_pairs01, w150D6Packet0331_pairs02, w150D6Packet0331_pairs03, w150D6Packet0331_pairs04, w150D6Packet0331_pairs05, w150D6Packet0331_pairs06, w150D6Packet0331_pairs07, w150D6Packet0331_pairs08, w150D6Packet0331_pairs09, w150D6Packet0331_pairs10, w150D6Packet0331_pairs11, w150D6Packet0331_pairs12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes01 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes02 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes03 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes04 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes05 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes06 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes07 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes08 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes09 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes10 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes11 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes12 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes13 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes14 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes15 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volumes_all : sliceLedger (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0331_volumes01, w150D6Packet0331_volumes02, w150D6Packet0331_volumes03, w150D6Packet0331_volumes04, w150D6Packet0331_volumes05, w150D6Packet0331_volumes06, w150D6Packet0331_volumes07, w150D6Packet0331_volumes08, w150D6Packet0331_volumes09, w150D6Packet0331_volumes10, w150D6Packet0331_volumes11, w150D6Packet0331_volumes12, w150D6Packet0331_volumes13, w150D6Packet0331_volumes14, w150D6Packet0331_volumes15] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0331 : List (ChamberPacket 5) := [w150D6Packet0331Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_checked : w150D6Packet0331.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0331_misc w150D6Packet0331_vertices_all_standard w150D6Packet0331_planes_all w150D6Packet0331_pairs_all w150D6Packet0331_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0331_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0331) 32651735040000000000000 49548153600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0332Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10838, 12288, 12338, 12378, 14832, 16526], 22⟩, [⟨![456, 562, 562, 562, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![1368, 1682, 1682, 1682, 2028, 2358], 3⟩, ⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 8], ![0, 1, 2, 6, 4, 8], ![0, 1, 3, 9, 10, 11], ![0, 1, 3, 4, 5, 11], ![0, 1, 3, 4, 10, 11], ![0, 1, 12, 6, 3, 4], ![0, 1, 12, 6, 7, 8], ![0, 1, 12, 6, 4, 8], ![0, 1, 12, 3, 4, 10], ![0, 1, 12, 3, 9, 10], ![0, 1, 12, 13, 7, 8], ![0, 1, 12, 13, 14, 8], ![0, 1, 12, 4, 14, 8], ![0, 1, 12, 4, 10, 14], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 3, 4], ![0, 15, 2, 6, 7, 8], ![0, 15, 2, 6, 4, 8], ![0, 15, 16, 2, 4, 5], ![0, 15, 16, 2, 4, 8], ![0, 15, 16, 17, 2, 8], ![0, 15, 16, 3, 4, 5], ![0, 16, 3, 9, 10, 11], ![0, 16, 3, 4, 5, 11], ![0, 16, 3, 4, 10, 11], ![0, 16, 18, 9, 10, 11], ![0, 16, 1, 2, 4, 5], ![0, 16, 1, 2, 4, 8], ![0, 16, 1, 4, 5, 11], ![0, 16, 1, 4, 10, 11], ![0, 16, 1, 4, 14, 8], ![0, 16, 1, 4, 10, 14], ![0, 16, 19, 1, 2, 8], ![0, 16, 19, 1, 14, 8], ![0, 16, 19, 17, 2, 8], ![0, 16, 18, 1, 10, 11], ![0, 16, 18, 1, 10, 14], ![0, 16, 18, 19, 1, 14]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨98, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨114630, 0⟩⟩, [0, 16], [1, 2, 3, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 49⟩], ⟨0, 35388⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1686, 0⟩⟩, [0, 1, 2, 3, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1124⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 49⟩], ⟨0, 85968⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [20, 21, 22, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 23256⟩⟩, [1, 7, 17], [2, 8, 18]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1824⟩⟩, [1, 7, 17], [3, 9, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨912, 0⟩⟩, [2, 8, 12, 13, 18], [3, 9, 14, 15, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 3372⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨64, 0⟩, ⟨32, 0⟩, ⟨49, 0⟩], ⟨85968, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1128⟩⟩, [7, 8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [7, 8, 9], [14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨16, 0⟩, ⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 32⟩, ⟨32, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨0, 4080⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 16⟩, ⟨16, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨10512, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 216⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 30672⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 149⟩, ⟨0, 145⟩, ⟨0, 98⟩], ⟨0, 229260⟩⟩, [16, 17, 18, 19], [23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩], ⟨0, 30892⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 149⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 244164⟩⟩, [20, 28], [21, 29]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 149⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 244164⟩⟩, [20, 21, 28, 29, 30, 31, 32, 33], [22, 34, 35, 36]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨149, 0⟩, ⟨149, 0⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨244164, 0⟩⟩, [20, 21, 22], [23]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨147, 0⟩], ⟨92676, 0⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 147⟩], ⟨0, 151824⟩⟩, [24, 25, 26], [27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 59148⟩⟩, [24, 25, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 43⟩, ⟨0, 147⟩], ⟨0, 92676⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [28, 29, 32, 34, 35, 36], [30, 31, 33, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 6⟩], ⟨0, 7404⟩⟩, [28, 29, 30], [31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 6⟩], ⟨0, 7404⟩⟩, [28, 29, 30, 31, 32, 33], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 59148⟩⟩, [30, 31, 37], [32, 33, 38]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨0, 90⟩], ⟨0, 51912⟩⟩, [34], [35]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨90, 0⟩], ⟨51912, 0⟩⟩, [34, 35], [36]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 49⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 59148⟩⟩, [37, 38], [39]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 11, 11, 12, 12, 13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 11, 11, 12, 12, 13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 12, 12, 13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 15, 15, 16, 16, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [15, 15, 16, 16, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [17, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [18, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 0, 5, 5, 5, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [6, 7, 5, 5, 5, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [8, 5, 5, 5, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [5, 5, 5, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 23, 24, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 24, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [24, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 25, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [28, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [22, 29, 29, 30, 30, 23, 23, 23, 31, 31, 31], [29, 29, 30, 30, 23, 23, 23, 31, 31, 31], [30, 32, 32, 23, 23, 23, 31, 31, 31], [32, 32, 23, 23, 23, 31, 31, 31], [29, 23, 23, 23, 31, 31, 31], [23, 23, 23, 31, 31, 31], [33, 34, 29, 29, 29], [34, 29, 29, 29], [29, 29, 29], [32, 35], [35], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨8, by decide⟩],
    161390602950985728260060282036118072660851465084627608299104520761159663043675097276169184564287253477952556836979736576⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_misc : w150D6Packet0332Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_vertices01 : sliceAll w150D6Packet0332Packet.geometry.vertices (fastVertexTest w150D6Packet0332Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_vertices02 : sliceAll w150D6Packet0332Packet.geometry.vertices (fastVertexTest w150D6Packet0332Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_vertices03 : sliceAll w150D6Packet0332Packet.geometry.vertices (fastVertexTest w150D6Packet0332Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_vertices04 : sliceAll w150D6Packet0332Packet.geometry.vertices (fastVertexTest w150D6Packet0332Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_vertices05 : sliceAll w150D6Packet0332Packet.geometry.vertices (fastVertexTest w150D6Packet0332Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_vertices_all : sliceLedger w150D6Packet0332Packet.geometry.vertices (fastVertexTest w150D6Packet0332Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0332_vertices01, w150D6Packet0332_vertices02, w150D6Packet0332_vertices03, w150D6Packet0332_vertices04, w150D6Packet0332_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_vertices_all_standard : sliceLedger w150D6Packet0332Packet.geometry.vertices (w150D6Packet0332Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0332_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes01 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes02 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes03 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes04 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes05 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes06 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes07 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes08 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes09 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes10 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes11 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes12 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_planes_all : sliceLedger w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0332_planes01, w150D6Packet0332_planes02, w150D6Packet0332_planes03, w150D6Packet0332_planes04, w150D6Packet0332_planes05, w150D6Packet0332_planes06, w150D6Packet0332_planes07, w150D6Packet0332_planes08, w150D6Packet0332_planes09, w150D6Packet0332_planes10, w150D6Packet0332_planes11, w150D6Packet0332_planes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_pairs01 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_pairs02 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_pairs03 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_pairs04 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_pairs05 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_pairs06 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_pairs07 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_pairs08 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_pairs09 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_pairs10 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_pairs_all : sliceLedger (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0332_pairs01, w150D6Packet0332_pairs02, w150D6Packet0332_pairs03, w150D6Packet0332_pairs04, w150D6Packet0332_pairs05, w150D6Packet0332_pairs06, w150D6Packet0332_pairs07, w150D6Packet0332_pairs08, w150D6Packet0332_pairs09, w150D6Packet0332_pairs10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes01 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes02 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes03 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes04 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes05 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes06 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes07 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes08 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes09 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes10 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes11 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes12 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes13 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes14 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volumes_all : sliceLedger (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0332_volumes01, w150D6Packet0332_volumes02, w150D6Packet0332_volumes03, w150D6Packet0332_volumes04, w150D6Packet0332_volumes05, w150D6Packet0332_volumes06, w150D6Packet0332_volumes07, w150D6Packet0332_volumes08, w150D6Packet0332_volumes09, w150D6Packet0332_volumes10, w150D6Packet0332_volumes11, w150D6Packet0332_volumes12, w150D6Packet0332_volumes13, w150D6Packet0332_volumes14] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0332 : List (ChamberPacket 5) := [w150D6Packet0332Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_checked : w150D6Packet0332.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0332_misc w150D6Packet0332_vertices_all_standard w150D6Packet0332_planes_all w150D6Packet0332_pairs_all w150D6Packet0332_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0332_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0332) 32651735040000000000000 1759545600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0333Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12514, 13182, 14246, 16622, 17528, 19508], 26⟩, [⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 3, 8, 4, 5], ![0, 1, 3, 8, 5, 9], ![0, 1, 3, 10, 8, 9], ![0, 1, 11, 6, 4, 5], ![0, 1, 11, 6, 7, 5], ![0, 1, 11, 8, 4, 5], ![0, 1, 11, 8, 5, 9], ![0, 1, 11, 12, 7, 5], ![0, 1, 11, 12, 5, 9], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 14, 2, 3, 4], ![0, 13, 14, 2, 6, 4], ![0, 13, 14, 15, 6, 4], ![0, 13, 14, 15, 16, 4], ![0, 13, 14, 17, 3, 4], ![0, 13, 14, 17, 16, 4], ![0, 13, 18, 3, 4, 5], ![0, 13, 18, 17, 3, 4], ![0, 13, 18, 17, 16, 4], ![0, 18, 3, 8, 4, 5], ![0, 18, 3, 8, 5, 9], ![0, 18, 3, 10, 8, 9], ![0, 18, 17, 3, 8, 4], ![0, 18, 17, 3, 10, 8], ![0, 18, 17, 19, 8, 4], ![0, 18, 17, 19, 16, 4], ![0, 18, 17, 20, 10, 8], ![0, 18, 17, 20, 19, 8], ![0, 18, 21, 10, 8, 9], ![0, 18, 21, 20, 10, 8], ![0, 18, 21, 20, 19, 8], ![0, 22, 1, 2, 3, 4], ![0, 22, 1, 2, 6, 4], ![0, 22, 1, 3, 8, 4], ![0, 22, 1, 3, 10, 8], ![0, 22, 1, 11, 6, 4], ![0, 22, 1, 11, 8, 4], ![0, 22, 23, 11, 6, 4], ![0, 22, 23, 11, 8, 4], ![0, 22, 23, 15, 6, 4], ![0, 22, 23, 15, 16, 4], ![0, 22, 23, 19, 8, 4], ![0, 22, 23, 19, 16, 4], ![0, 22, 14, 2, 3, 4], ![0, 22, 14, 2, 6, 4], ![0, 22, 14, 15, 6, 4], ![0, 22, 14, 15, 16, 4], ![0, 22, 14, 17, 3, 4], ![0, 22, 14, 17, 16, 4], ![0, 22, 17, 3, 8, 4], ![0, 22, 17, 3, 10, 8], ![0, 22, 17, 19, 8, 4], ![0, 22, 17, 19, 16, 4], ![0, 22, 17, 20, 10, 8], ![0, 22, 17, 20, 19, 8]], [
      ⟨⟨![⟨525, 0⟩, ⟨0, 86⟩, ⟨0, 86⟩, ⟨713, 0⟩, ⟨713, 0⟩], ⟨1100880, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 64⟩], ⟨0, 51588⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 26⟩], ⟨0, 324⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 36, 37, 38, 39, 40, 41, 42, 43, 46], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 44, 45, 47, 48, 49, 50, 51, 52, 53]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 23856⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨525, 0⟩, ⟨8, 0⟩, ⟨0, 180⟩, ⟨713, 0⟩, ⟨713, 0⟩], ⟨1100880, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 126⟩, ⟨73, 0⟩, ⟨39, 0⟩, ⟨0, 182⟩, ⟨0, 896⟩], ⟨0, 722232⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 169⟩, ⟨26, 0⟩, ⟨26, 0⟩, ⟨0, 229⟩, ⟨0, 705⟩], ⟨0, 675288⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨169, 0⟩, ⟨0, 26⟩, ⟨0, 26⟩, ⟨229, 0⟩, ⟨195, 0⟩], ⟨332568, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [6, 7, 10, 40, 42, 44, 45], [8, 9, 11, 41, 43, 46, 47]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 26⟩], ⟨0, 324⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 71⟩], ⟨0, 26280⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨169, 0⟩, ⟨4, 0⟩, ⟨0, 56⟩, ⟨229, 0⟩, ⟨195, 0⟩], ⟨332568, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨1849, 0⟩, ⟨0, 172⟩, ⟨0, 172⟩, ⟨2225, 0⟩, ⟨0, 172⟩], ⟨2019588, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 64524⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 43836⟩⟩, [12, 13, 14], [21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 27276⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨0, 37620⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨1849, 0⟩, ⟨16, 0⟩, ⟨0, 360⟩, ⟨2225, 0⟩, ⟨0, 172⟩], ⟨2019588, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 137⟩, ⟨0, 43⟩, ⟨0, 90⟩, ⟨0, 90⟩], ⟨0, 253260⟩⟩, [15, 36, 48], [16, 37, 49]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 4⟩], ⟨0, 59244⟩⟩, [15, 16, 48, 49], [17, 18, 50, 51]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨16, 0⟩, ⟨8, 0⟩, ⟨0, 39⟩, ⟨12, 0⟩], ⟨0, 23148⟩⟩, [15, 16, 48, 49], [19, 20, 52, 53]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩], ⟨0, 41196⟩⟩, [17, 44, 50], [18, 45, 51]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [17, 18, 42, 43, 44, 45, 46, 47, 50, 51], [19, 20, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 50220⟩⟩, [19, 22, 52], [20, 23, 53]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 54180⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨43, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 630⟩], ⟨0, 381864⟩⟩, [24, 27], [25, 28]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 45⟩], ⟨0, 45336⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨0, 641⟩, ⟨4, 0⟩, ⟨64, 0⟩, ⟨0, 765⟩, ⟨0, 765⟩], ⟨0, 1276392⟩⟩, [24, 25, 26], [27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 45⟩], ⟨0, 44016⟩⟩, [24, 25, 26, 27, 28], [31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 641⟩, ⟨4, 0⟩, ⟨64, 0⟩, ⟨0, 675⟩, ⟨0, 765⟩], ⟨0, 1216992⟩⟩, [27, 28], [29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 26412⟩⟩, [27, 28, 29, 30, 31, 32], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨90, 0⟩], ⟨4332, 0⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 45⟩], ⟨0, 28392⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [31, 34, 58], [32, 35, 59]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17604⟩⟩, [33], [34, 35]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 45⟩], ⟨0, 17388⟩⟩, [36, 37], [38, 39]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 34524⟩⟩, [36, 37], [40, 41]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 19⟩], ⟨0, 31560⟩⟩, [36, 37, 38, 39, 40, 41], [42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 13512⟩⟩, [36, 37, 38, 39, 40, 41], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨43, 0⟩, ⟨13, 0⟩, ⟨28, 0⟩, ⟨0, 210⟩], ⟨0, 81144⟩⟩, [38], [39]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 43⟩, ⟨0, 13⟩, ⟨0, 28⟩, ⟨0, 45⟩], ⟨0, 90216⟩⟩, [38, 39], [40, 41]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩], ⟨0, 22536⟩⟩, [42, 43], [46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨34980, 0⟩⟩, [42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 41⟩], ⟨0, 16932⟩⟩, [48, 49, 50, 51, 52, 53], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨56, 0⟩, ⟨127, 0⟩, ⟨41, 0⟩, ⟨56, 0⟩, ⟨0, 574⟩], ⟨0, 237048⟩⟩, [54], [55]⟩,
      ⟨⟨![⟨0, 607⟩, ⟨106, 0⟩, ⟨98, 0⟩, ⟨0, 607⟩, ⟨0, 697⟩], ⟨0, 1041144⟩⟩, [54, 55], [56, 57]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨0, 11⟩, ⟨0, 41⟩], ⟨0, 33672⟩⟩, [54, 55], [58, 59]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 18⟩, ⟨0, 6⟩, ⟨0, 53⟩, ⟨82, 0⟩], ⟨0, 16356⟩⟩, [56], [57]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨9, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 41⟩], ⟨0, 18048⟩⟩, [56, 57], [58, 59]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 9, 9, 9, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 9, 9, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 9, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 21, 21, 22, 22, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [21, 21, 22, 22, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [24, 25, 25, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [25, 25, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [26, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [27, 27, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [26, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [28, 29, 30, 30, 30, 30, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [29, 30, 30, 30, 30, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [30, 30, 30, 30, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [28, 33, 33, 31, 31, 34, 34, 34, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [33, 33, 31, 31, 34, 34, 34, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [35, 36, 36, 34, 34, 34, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [36, 36, 34, 34, 34, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [37, 34, 34, 34, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [34, 34, 34, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [38, 38, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [37, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [20, 39, 39, 40, 40, 41, 41, 41, 41, 41, 41, 3, 3, 3, 3, 3, 3, 42, 42, 42, 42, 42, 42], [39, 39, 40, 40, 41, 41, 41, 41, 41, 41, 3, 3, 3, 3, 3, 3, 42, 42, 42, 42, 42, 42], [43, 44, 44, 41, 41, 41, 41, 41, 41, 3, 3, 3, 3, 3, 3, 42, 42, 42, 42, 42, 42], [44, 44, 41, 41, 41, 41, 41, 41, 3, 3, 3, 3, 3, 3, 42, 42, 42, 42, 42, 42], [10, 41, 41, 41, 41, 41, 41, 3, 3, 3, 3, 3, 3, 42, 42, 42, 42, 42, 42], [41, 41, 41, 41, 41, 41, 3, 3, 3, 3, 3, 3, 42, 42, 42, 42, 42, 42], [10, 3, 3, 45, 45, 46, 46, 46, 46, 46, 46, 25, 25, 25, 25, 25, 25], [3, 3, 45, 45, 46, 46, 46, 46, 46, 46, 25, 25, 25, 25, 25, 25], [24, 10, 10, 46, 46, 46, 46, 46, 46, 25, 25, 25, 25, 25, 25], [10, 10, 46, 46, 46, 46, 46, 46, 25, 25, 25, 25, 25, 25], [3, 46, 46, 46, 46, 46, 46, 25, 25, 25, 25, 25, 25], [46, 46, 46, 46, 46, 46, 25, 25, 25, 25, 25, 25], [20, 21, 21, 22, 22, 47, 47, 47, 47, 47, 47], [21, 21, 22, 22, 47, 47, 47, 47, 47, 47], [24, 25, 25, 47, 47, 47, 47, 47, 47], [25, 25, 47, 47, 47, 47, 47, 47], [26, 47, 47, 47, 47, 47, 47], [47, 47, 47, 47, 47, 47], [48, 49, 49, 50, 50], [49, 49, 50, 50], [51, 52, 52], [52, 52], [37], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0569 w150MassD6Chunk0569_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0569 w150MassD6Chunk0569_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0569 w150MassD6Chunk0569_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0569 w150MassD6Chunk0569_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0569 w150MassD6Chunk0569_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0569 w150MassD6Chunk0569_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0569 w150MassD6Chunk0569_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0569 w150MassD6Chunk0569_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0569 w150MassD6Chunk0569_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0569 w150MassD6Chunk0569_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0570 w150MassD6Chunk0570_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0570 w150MassD6Chunk0570_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0570 w150MassD6Chunk0570_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0570 w150MassD6Chunk0570_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0570 w150MassD6Chunk0570_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0570 w150MassD6Chunk0570_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0570 w150MassD6Chunk0570_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0570 w150MassD6Chunk0570_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0570 w150MassD6Chunk0570_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0570 w150MassD6Chunk0570_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0571 w150MassD6Chunk0571_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0571 w150MassD6Chunk0571_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0571 w150MassD6Chunk0571_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0571 w150MassD6Chunk0571_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0571 w150MassD6Chunk0571_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0571 w150MassD6Chunk0571_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0571 w150MassD6Chunk0571_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0571 w150MassD6Chunk0571_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0571 w150MassD6Chunk0571_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0572 w150MassD6Chunk0572_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0572 w150MassD6Chunk0572_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0572 w150MassD6Chunk0572_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0572 w150MassD6Chunk0572_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0572 w150MassD6Chunk0572_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0572 w150MassD6Chunk0572_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0572 w150MassD6Chunk0572_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0572 w150MassD6Chunk0572_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0572 w150MassD6Chunk0572_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0572 w150MassD6Chunk0572_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0573 w150MassD6Chunk0573_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0573 w150MassD6Chunk0573_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0573 w150MassD6Chunk0573_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0573 w150MassD6Chunk0573_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0573 w150MassD6Chunk0573_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0573 w150MassD6Chunk0573_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0573 w150MassD6Chunk0573_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0573 w150MassD6Chunk0573_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0573 w150MassD6Chunk0573_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0573 w150MassD6Chunk0573_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0573 w150MassD6Chunk0573_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0574 w150MassD6Chunk0574_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0574 w150MassD6Chunk0574_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0574 w150MassD6Chunk0574_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0574 w150MassD6Chunk0574_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0574 w150MassD6Chunk0574_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0574 w150MassD6Chunk0574_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0574 w150MassD6Chunk0574_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0574 w150MassD6Chunk0574_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0574 w150MassD6Chunk0574_checked ⟨8, by decide⟩],
    161390602950985728260060282036118072660851465084627830666008378919659375697545775631318752716913344362969037831703363584⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0334Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8810, 9066, 9578, 11682, 12136, 13528], 18⟩, [⟨![494, 494, 494, 660, 672, 786], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![524, 524, 524, 660, 676, 692], 1⟩, ⟨![524, 524, 524, 660, 672, 696], 1⟩, ⟨![1478, 1478, 1478, 1980, 2028, 2358], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 5, 10], ![0, 1, 8, 11, 7, 5], ![0, 1, 8, 11, 5, 10], ![0, 1, 3, 9, 4, 5], ![0, 1, 3, 9, 5, 10], ![0, 1, 3, 12, 9, 10], ![0, 13, 14, 12, 9, 10], ![0, 13, 3, 9, 4, 5], ![0, 13, 3, 9, 5, 10], ![0, 13, 3, 12, 9, 10], ![0, 15, 13, 3, 4, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 4, 5], ![0, 15, 2, 6, 7, 5]], [
      ⟨⟨![⟨0, 184⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 90⟩, ⟨0, 90⟩], ⟨0, 253260⟩⟩, [0, 17], [1, 2, 18, 19]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 34524⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 45⟩], ⟨0, 17388⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨101436, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨12388, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 92⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 126630⟩⟩, [1, 3, 18], [2, 4, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 34524⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨28, 0⟩, ⟨45, 0⟩], ⟨90216, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 30240⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 58⟩, ⟨2, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 45⟩], ⟨0, 90216⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨140, 0⟩, ⟨73, 0⟩, ⟨39, 0⟩, ⟨84, 0⟩, ⟨0, 630⟩], ⟨0, 243432⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨28, 0⟩, ⟨0, 210⟩], ⟨0, 81144⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 58⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 45⟩, ⟨630, 0⟩], ⟨352164, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨27276, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨43, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 630⟩], ⟨0, 381864⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 630⟩], ⟨0, 381864⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨0, 184⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 141⟩, ⟨0, 90⟩], ⟨0, 286920⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [10, 10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [6, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [11, 12, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 13, 14, 14, 14, 14], [15, 16, 14, 14, 14, 14], [16, 14, 14, 14, 14], [14, 14, 14, 14], [17, 17, 17], [0, 0], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0574 w150MassD6Chunk0574_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0576 w150MassD6Chunk0576_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0576 w150MassD6Chunk0576_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0576 w150MassD6Chunk0576_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0576 w150MassD6Chunk0576_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0576 w150MassD6Chunk0576_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0576 w150MassD6Chunk0576_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0577 w150MassD6Chunk0577_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0577 w150MassD6Chunk0577_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0577 w150MassD6Chunk0577_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0577 w150MassD6Chunk0577_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0577 w150MassD6Chunk0577_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660851465084627830666008378919659375696832151784965772934840526406772965450599890944⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_misc : w150D6Packet0334Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_vertices01 : sliceAll w150D6Packet0334Packet.geometry.vertices (fastVertexTest w150D6Packet0334Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_vertices02 : sliceAll w150D6Packet0334Packet.geometry.vertices (fastVertexTest w150D6Packet0334Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_vertices03 : sliceAll w150D6Packet0334Packet.geometry.vertices (fastVertexTest w150D6Packet0334Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_vertices04 : sliceAll w150D6Packet0334Packet.geometry.vertices (fastVertexTest w150D6Packet0334Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_vertices_all : sliceLedger w150D6Packet0334Packet.geometry.vertices (fastVertexTest w150D6Packet0334Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0334_vertices01, w150D6Packet0334_vertices02, w150D6Packet0334_vertices03, w150D6Packet0334_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_vertices_all_standard : sliceLedger w150D6Packet0334Packet.geometry.vertices (w150D6Packet0334Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0334_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_planes01 : sliceAll w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_planes02 : sliceAll w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_planes03 : sliceAll w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_planes04 : sliceAll w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_planes05 : sliceAll w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_planes06 : sliceAll w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_planes_all : sliceLedger w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0334_planes01, w150D6Packet0334_planes02, w150D6Packet0334_planes03, w150D6Packet0334_planes04, w150D6Packet0334_planes05, w150D6Packet0334_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_pairs01 : sliceAll (List.range w150D6Packet0334Packet.geometry.faces.length) w150D6Packet0334Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_pairs02 : sliceAll (List.range w150D6Packet0334Packet.geometry.faces.length) w150D6Packet0334Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_pairs03 : sliceAll (List.range w150D6Packet0334Packet.geometry.faces.length) w150D6Packet0334Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_pairs04 : sliceAll (List.range w150D6Packet0334Packet.geometry.faces.length) w150D6Packet0334Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_pairs05 : sliceAll (List.range w150D6Packet0334Packet.geometry.faces.length) w150D6Packet0334Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_pairs_all : sliceLedger (List.range w150D6Packet0334Packet.geometry.faces.length) w150D6Packet0334Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0334_pairs01, w150D6Packet0334_pairs02, w150D6Packet0334_pairs03, w150D6Packet0334_pairs04, w150D6Packet0334_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_volumes01 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_volumes02 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_volumes03 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_volumes04 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_volumes05 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_volumes06 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_volumes07 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_volumes_all : sliceLedger (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0334_volumes01, w150D6Packet0334_volumes02, w150D6Packet0334_volumes03, w150D6Packet0334_volumes04, w150D6Packet0334_volumes05, w150D6Packet0334_volumes06, w150D6Packet0334_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0334 : List (ChamberPacket 5) := [w150D6Packet0334Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_checked : w150D6Packet0334.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0334_misc w150D6Packet0334_vertices_all_standard w150D6Packet0334_planes_all w150D6Packet0334_pairs_all w150D6Packet0334_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0334_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0334) 32651735040000000000000 425337607200 = true := by decide +kernel

end Goldbach.DS7.Finite

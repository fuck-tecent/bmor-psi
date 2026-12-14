import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data027
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data028

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data060 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0217Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10368, 10664, 11256, 12904, 13320, 13488], 20⟩, [⟨![532, 532, 532, 660, 672, 672], 1⟩, ⟨![536, 536, 536, 660, 660, 672], 1⟩, ⟨![1604, 1604, 1604, 1980, 1980, 2028], 3⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 3, 4, 5], ![0, 2, 9, 10, 11, 12], ![0, 2, 3, 4, 11, 12], ![0, 2, 3, 4, 5, 12], ![0, 2, 3, 10, 11, 12], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 4, 11, 12], ![0, 13, 14, 4, 5, 12], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 5, 12], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 3, 4, 11, 12], ![0, 13, 3, 4, 5, 12], ![0, 13, 3, 10, 11, 12]], [
      ⟨⟨![⟨33, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩], ⟨101160, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 8112⟩⟩, [0, 1, 2, 3, 8, 9, 12, 14, 15, 16], [4, 5, 6, 7, 10, 11, 13, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨11928, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨102480, 0⟩⟩, [1, 8, 14], [2, 9, 15]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 102480⟩⟩, [1, 2, 14, 15], [3, 16]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨126, 0⟩, ⟨126, 0⟩, ⟨117, 0⟩, ⟨82, 0⟩], ⟨328632, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨39128, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨129, 0⟩, ⟨123, 0⟩, ⟨123, 0⟩, ⟨82, 0⟩], ⟨332592, 0⟩⟩, [5, 10, 17], [6, 11, 18]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 126⟩, ⟨0, 126⟩, ⟨0, 123⟩, ⟨0, 82⟩], ⟨0, 332592⟩⟩, [5, 6, 17, 18], [7, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩], ⟨13248, 0⟩⟩, [8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 13⟩], ⟨0, 13248⟩⟩, [8, 9, 10, 11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 41⟩, ⟨0, 39⟩], ⟨0, 118704⟩⟩, [8, 9, 10, 11, 12, 13], [17, 18, 19]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨118704, 0⟩⟩, [10, 11], [12, 13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 1, 1, 9, 9, 10, 10, 10, 11, 11, 11], [1, 1, 9, 9, 10, 10, 10, 11, 11, 11], [7, 12, 12, 10, 10, 10, 11, 11, 11], [12, 12, 10, 10, 10, 11, 11, 11], [1, 10, 10, 10, 11, 11, 11], [10, 10, 10, 11, 11, 11], [3, 4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901348455975827241815526358055420361441894296404141164757970381201243535059489753399296⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_misc : w150D6Packet0217Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_vertices01 : sliceAll w150D6Packet0217Packet.geometry.vertices (fastVertexTest w150D6Packet0217Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_vertices02 : sliceAll w150D6Packet0217Packet.geometry.vertices (fastVertexTest w150D6Packet0217Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_vertices03 : sliceAll w150D6Packet0217Packet.geometry.vertices (fastVertexTest w150D6Packet0217Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_vertices04 : sliceAll w150D6Packet0217Packet.geometry.vertices (fastVertexTest w150D6Packet0217Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_vertices_all : sliceLedger w150D6Packet0217Packet.geometry.vertices (fastVertexTest w150D6Packet0217Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0217_vertices01, w150D6Packet0217_vertices02, w150D6Packet0217_vertices03, w150D6Packet0217_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_vertices_all_standard : sliceLedger w150D6Packet0217Packet.geometry.vertices (w150D6Packet0217Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0217_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_planes01 : sliceAll w150D6Packet0217Packet.geometry.planes (fun G => G.check w150D6Packet0217Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_planes02 : sliceAll w150D6Packet0217Packet.geometry.planes (fun G => G.check w150D6Packet0217Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_planes03 : sliceAll w150D6Packet0217Packet.geometry.planes (fun G => G.check w150D6Packet0217Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_planes04 : sliceAll w150D6Packet0217Packet.geometry.planes (fun G => G.check w150D6Packet0217Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_planes05 : sliceAll w150D6Packet0217Packet.geometry.planes (fun G => G.check w150D6Packet0217Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_planes_all : sliceLedger w150D6Packet0217Packet.geometry.planes (fun G => G.check w150D6Packet0217Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0217_planes01, w150D6Packet0217_planes02, w150D6Packet0217_planes03, w150D6Packet0217_planes04, w150D6Packet0217_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_pairs01 : sliceAll (List.range w150D6Packet0217Packet.geometry.faces.length) w150D6Packet0217Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_pairs02 : sliceAll (List.range w150D6Packet0217Packet.geometry.faces.length) w150D6Packet0217Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_pairs03 : sliceAll (List.range w150D6Packet0217Packet.geometry.faces.length) w150D6Packet0217Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_pairs04 : sliceAll (List.range w150D6Packet0217Packet.geometry.faces.length) w150D6Packet0217Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_pairs05 : sliceAll (List.range w150D6Packet0217Packet.geometry.faces.length) w150D6Packet0217Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_pairs_all : sliceLedger (List.range w150D6Packet0217Packet.geometry.faces.length) w150D6Packet0217Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0217_pairs01, w150D6Packet0217_pairs02, w150D6Packet0217_pairs03, w150D6Packet0217_pairs04, w150D6Packet0217_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_volumes01 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_volumes02 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_volumes03 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_volumes04 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_volumes05 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_volumes06 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_volumes07 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_volumes_all : sliceLedger (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0217_volumes01, w150D6Packet0217_volumes02, w150D6Packet0217_volumes03, w150D6Packet0217_volumes04, w150D6Packet0217_volumes05, w150D6Packet0217_volumes06, w150D6Packet0217_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0217 : List (ChamberPacket 5) := [w150D6Packet0217Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_checked : w150D6Packet0217.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0217_misc w150D6Packet0217_vertices_all_standard w150D6Packet0217_planes_all w150D6Packet0217_pairs_all w150D6Packet0217_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0217_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0217) 32651735040000000000000 117556992000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0218Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7376, 8500, 9820, 10520, 10600, 10784], 16⟩, [⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 3, 8, 4, 5], ![0, 1, 3, 8, 9, 5], ![0, 1, 3, 10, 8, 9], ![0, 1, 6, 3, 9, 5], ![0, 1, 6, 3, 10, 9], ![0, 1, 6, 11, 9, 5], ![0, 1, 6, 11, 7, 5], ![0, 1, 6, 12, 10, 9], ![0, 1, 6, 12, 11, 9], ![0, 13, 14, 3, 4, 5], ![0, 13, 3, 8, 4, 5], ![0, 13, 3, 8, 9, 5], ![0, 13, 3, 10, 8, 9], ![0, 15, 14, 3, 4, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 3, 5], ![0, 15, 2, 6, 7, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [0, 3, 4, 5, 17], [1, 2, 6, 7, 8, 9, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 44⟩, ⟨0, 46⟩, ⟨0, 44⟩, ⟨0, 45⟩], ⟨0, 132012⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 14⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 15⟩], ⟨0, 37332⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩, ⟨8, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨13716, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5196, 0⟩⟩, [1, 6, 7, 10, 18], [2, 8, 9, 11, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨20016, 0⟩⟩, [3, 13], [4, 14]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨45756, 0⟩⟩, [3, 4, 13, 14], [5, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 28⟩, ⟨0, 32⟩, ⟨11, 0⟩, ⟨0, 30⟩], ⟨0, 48924⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨27, 0⟩, ⟨25, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨82056, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨38, 0⟩, ⟨40, 0⟩, ⟨26, 0⟩, ⟨39, 0⟩], ⟨99684, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨14508, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨49716, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨62520, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 7, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4], [7, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4], [0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4], [8, 5, 5, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [5, 5, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [10, 11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [5, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [12, 12, 12, 13, 13, 13, 13], [6, 7, 13, 13, 13, 13], [7, 13, 13, 13, 13], [13, 13, 13, 13], [14, 14, 14], [0, 0], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901348455975827241599846784705661039610862524529497087665832634826864111030134886105088⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_misc : w150D6Packet0218Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_vertices01 : sliceAll w150D6Packet0218Packet.geometry.vertices (fastVertexTest w150D6Packet0218Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_vertices02 : sliceAll w150D6Packet0218Packet.geometry.vertices (fastVertexTest w150D6Packet0218Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_vertices03 : sliceAll w150D6Packet0218Packet.geometry.vertices (fastVertexTest w150D6Packet0218Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_vertices04 : sliceAll w150D6Packet0218Packet.geometry.vertices (fastVertexTest w150D6Packet0218Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_vertices_all : sliceLedger w150D6Packet0218Packet.geometry.vertices (fastVertexTest w150D6Packet0218Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0218_vertices01, w150D6Packet0218_vertices02, w150D6Packet0218_vertices03, w150D6Packet0218_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_vertices_all_standard : sliceLedger w150D6Packet0218Packet.geometry.vertices (w150D6Packet0218Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0218_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_planes01 : sliceAll w150D6Packet0218Packet.geometry.planes (fun G => G.check w150D6Packet0218Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_planes02 : sliceAll w150D6Packet0218Packet.geometry.planes (fun G => G.check w150D6Packet0218Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_planes03 : sliceAll w150D6Packet0218Packet.geometry.planes (fun G => G.check w150D6Packet0218Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_planes04 : sliceAll w150D6Packet0218Packet.geometry.planes (fun G => G.check w150D6Packet0218Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_planes05 : sliceAll w150D6Packet0218Packet.geometry.planes (fun G => G.check w150D6Packet0218Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_planes_all : sliceLedger w150D6Packet0218Packet.geometry.planes (fun G => G.check w150D6Packet0218Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0218_planes01, w150D6Packet0218_planes02, w150D6Packet0218_planes03, w150D6Packet0218_planes04, w150D6Packet0218_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_pairs01 : sliceAll (List.range w150D6Packet0218Packet.geometry.faces.length) w150D6Packet0218Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_pairs02 : sliceAll (List.range w150D6Packet0218Packet.geometry.faces.length) w150D6Packet0218Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_pairs03 : sliceAll (List.range w150D6Packet0218Packet.geometry.faces.length) w150D6Packet0218Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_pairs04 : sliceAll (List.range w150D6Packet0218Packet.geometry.faces.length) w150D6Packet0218Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_pairs05 : sliceAll (List.range w150D6Packet0218Packet.geometry.faces.length) w150D6Packet0218Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_pairs_all : sliceLedger (List.range w150D6Packet0218Packet.geometry.faces.length) w150D6Packet0218Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0218_pairs01, w150D6Packet0218_pairs02, w150D6Packet0218_pairs03, w150D6Packet0218_pairs04, w150D6Packet0218_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_volumes01 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_volumes02 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_volumes03 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_volumes04 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_volumes05 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_volumes06 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_volumes07 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_volumes_all : sliceLedger (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0218_volumes01, w150D6Packet0218_volumes02, w150D6Packet0218_volumes03, w150D6Packet0218_volumes04, w150D6Packet0218_volumes05, w150D6Packet0218_volumes06, w150D6Packet0218_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0218 : List (ChamberPacket 5) := [w150D6Packet0218Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_checked : w150D6Packet0218.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0218_misc w150D6Packet0218_vertices_all_standard w150D6Packet0218_planes_all w150D6Packet0218_pairs_all w150D6Packet0218_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0218_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0218) 32651735040000000000000 3077913600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0219Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12700, 14054, 15562, 16436, 17320, 17528], 26⟩, [⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 7, 4, 5], ![0, 1, 10, 7, 8, 5], ![0, 1, 10, 11, 7, 8], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 3, 6, 5], ![0, 1, 12, 10, 4, 5], ![0, 13, 14, 4, 15, 16], ![0, 13, 14, 3, 4, 16], ![0, 13, 14, 3, 17, 16], ![0, 13, 3, 4, 5, 18], ![0, 13, 3, 4, 18, 16], ![0, 13, 3, 6, 5, 18], ![0, 13, 3, 6, 19, 18], ![0, 13, 3, 19, 17, 16], ![0, 13, 3, 19, 18, 16], ![0, 13, 4, 5, 20, 18], ![0, 13, 4, 20, 15, 16], ![0, 13, 4, 20, 18, 16], ![0, 21, 1, 2, 3, 6], ![0, 21, 1, 2, 9, 6], ![0, 21, 1, 12, 3, 6], ![0, 21, 13, 14, 3, 17], ![0, 21, 13, 3, 6, 19], ![0, 21, 13, 3, 19, 17], ![0, 21, 2, 13, 3, 6], ![0, 21, 2, 13, 14, 3], ![0, 21, 2, 9, 13, 6], ![0, 21, 22, 12, 3, 6], ![0, 21, 22, 3, 6, 19], ![0, 21, 22, 3, 19, 17], ![0, 22, 12, 3, 4, 5], ![0, 22, 12, 3, 6, 5], ![0, 22, 12, 10, 4, 5], ![0, 22, 3, 4, 5, 18], ![0, 22, 3, 4, 18, 16], ![0, 22, 3, 6, 5, 18], ![0, 22, 3, 6, 19, 18], ![0, 22, 3, 19, 17, 16], ![0, 22, 3, 19, 18, 16], ![0, 22, 23, 10, 4, 5], ![0, 22, 23, 4, 5, 18], ![0, 22, 23, 4, 18, 16], ![0, 24, 1, 2, 3, 4], ![0, 24, 1, 2, 7, 4], ![0, 24, 1, 10, 7, 4], ![0, 24, 1, 10, 11, 7], ![0, 24, 1, 12, 3, 4], ![0, 24, 1, 12, 10, 4], ![0, 24, 14, 4, 15, 16], ![0, 24, 14, 3, 4, 16], ![0, 24, 14, 3, 17, 16], ![0, 24, 21, 1, 2, 3], ![0, 24, 21, 1, 12, 3], ![0, 24, 21, 14, 3, 17], ![0, 24, 21, 2, 14, 3], ![0, 24, 21, 22, 12, 3], ![0, 24, 21, 22, 3, 17], ![0, 24, 22, 12, 3, 4], ![0, 24, 22, 12, 10, 4], ![0, 24, 22, 3, 4, 16], ![0, 24, 22, 3, 17, 16], ![0, 24, 22, 23, 10, 4], ![0, 24, 22, 23, 4, 16], ![0, 24, 21, 1, 10, 11], ![0, 24, 21, 1, 12, 10], ![0, 24, 21, 22, 12, 10], ![0, 24, 21, 22, 23, 10], ![0, 24, 21, 23, 10, 11], ![0, 24, 21, 23, 25, 11]], [
      ⟨⟨![⟨78, 0⟩, ⟨77, 0⟩, ⟨73, 0⟩, ⟨82, 0⟩, ⟨77, 0⟩], ⟨226632, 0⟩⟩, [0, 9], [1, 10]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 7⟩], ⟨0, 21624⟩⟩, [0, 1, 4, 48], [2, 3, 5, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 20⟩, ⟨0, 22⟩, ⟨2, 0⟩, ⟨0, 7⟩], ⟨0, 27240⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 22⟩, ⟨0, 21⟩], ⟨0, 62064⟩⟩, [0, 1, 2, 3, 4, 5, 48, 49], [6, 7, 8, 50, 51]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 2⟩, ⟨7, 0⟩], ⟨27240, 0⟩⟩, [0, 1, 2, 3, 4, 5, 48, 49], [9, 10, 11, 52, 53]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨5400, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 48, 49, 50, 51, 52, 53], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 54, 55, 56]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨7656, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 48, 49, 50, 51, 52, 53], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 57, 58, 59, 60, 61, 62]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 48, 49, 50, 51, 52, 53], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 63, 64, 65, 66, 67, 68]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨43632, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 69⟩, ⟨0, 75⟩, ⟨0, 0⟩, ⟨0, 28⟩], ⟨0, 103344⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨44, 0⟩, ⟨42, 0⟩], ⟨124128, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 132⟩, ⟨0, 195⟩, ⟨0, 201⟩, ⟨0, 132⟩, ⟨0, 154⟩], ⟨0, 475728⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 126⟩, ⟨0, 126⟩, ⟨0, 126⟩, ⟨0, 132⟩, ⟨0, 85⟩], ⟨0, 344832⟩⟩, [6, 7, 50], [8, 51]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩], ⟨21624, 0⟩⟩, [6, 7, 8, 50, 51], [9, 10, 11, 52, 53]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨0, 75⟩, ⟨0, 75⟩, ⟨0, 82⟩, ⟨0, 77⟩], ⟨0, 226632⟩⟩, [9, 10, 52], [11, 53]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2712, 0⟩⟩, [12, 54], [13, 14, 55, 56]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 10332⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 45⟩], ⟨0, 51012⟩⟩, [12, 13, 14], [21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1128, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 54, 55, 56], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 57, 58, 59, 60, 61, 62]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 6060⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 54, 55, 56], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 63, 64, 65, 66, 67, 68]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 23⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 40284⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1596, 0⟩⟩, [13, 15, 16, 17, 55], [14, 18, 19, 20, 56]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 41⟩, ⟨30, 0⟩], ⟨0, 5076⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨26, 0⟩], ⟨35256, 0⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2712⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 14508⟩⟩, [17, 18, 28, 34, 41, 42], [19, 20, 29, 35, 43, 44]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨0, 39⟩], ⟨0, 29484⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 41⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [21, 46], [22, 23, 47]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨20016, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨46, 0⟩, ⟨44, 0⟩, ⟨46, 0⟩, ⟨59, 0⟩], ⟨141192, 0⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 59⟩], ⟨0, 141192⟩⟩, [24, 25, 57], [26, 58]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨30, 0⟩, ⟨43, 0⟩], ⟨112584, 0⟩⟩, [24, 25, 26, 57, 58], [27, 28, 29, 59]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨32, 0⟩, ⟨45, 0⟩], ⟨116160, 0⟩⟩, [24, 25, 26, 57, 58], [30, 31, 32, 60]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1788⟩⟩, [24, 25, 26, 57, 58], [33, 34, 35, 61, 62]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 57, 58, 59, 60, 61, 62], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 63, 64, 65, 66, 67, 68]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 66228⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 12⟩], ⟨0, 6948⟩⟩, [27], [28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1788, 0⟩⟩, [27, 28, 29, 59], [30, 31, 32, 60]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 58⟩], ⟨0, 139404⟩⟩, [27, 28, 29, 59], [33, 34, 35, 61, 62]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 1⟩], ⟨0, 16296⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨25032, 0⟩⟩, [30, 31], [32]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 60⟩], ⟨0, 142980⟩⟩, [30, 31, 32, 60], [33, 34, 35, 61, 62]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨33, 0⟩, ⟨46, 0⟩], ⟨117948, 0⟩⟩, [33, 61], [34, 35, 62]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨123, 0⟩, ⟨117, 0⟩, ⟨123, 0⟩, ⟨118, 0⟩], ⟨350148, 0⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 120⟩, ⟨0, 120⟩, ⟨0, 123⟩, ⟨0, 118⟩], ⟨0, 350148⟩⟩, [36, 37, 63], [38, 64]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨3, 0⟩, ⟨7, 0⟩], ⟨30540, 0⟩⟩, [36, 37, 38, 63, 64], [39, 40, 41, 42, 43, 44, 65, 66]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 8⟩], ⟨0, 22236⟩⟩, [36, 37, 38, 63, 64], [45, 46, 47, 67, 68]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨18528, 0⟩⟩, [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨273, 0⟩, ⟨297, 0⟩, ⟨39, 0⟩, ⟨275, 0⟩], ⟨545244, 0⟩⟩, [39], [40]⟩,
      ⟨⟨![⟨702, 0⟩, ⟨759, 0⟩, ⟨723, 0⟩, ⟨741, 0⟩, ⟨715, 0⟩], ⟨2131428, 0⟩⟩, [39, 40], [41, 42]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨57, 0⟩, ⟨57, 0⟩, ⟨39, 0⟩, ⟨55, 0⟩], ⟨143868, 0⟩⟩, [39, 40, 41, 65], [42, 43, 44, 66]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 57⟩, ⟨0, 57⟩, ⟨0, 57⟩, ⟨0, 55⟩], ⟨0, 163956⟩⟩, [39, 40, 41, 42, 43, 44, 65, 66], [45, 46, 47, 67, 68]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 19⟩, ⟨0, 20⟩, ⟨0, 13⟩, ⟨0, 26⟩], ⟨0, 54132⟩⟩, [43], [44]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 123⟩, ⟨0, 92⟩], ⟨0, 211380⟩⟩, [45, 67], [46, 47, 68]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨43632, 0⟩⟩, [48, 49, 50, 51, 52, 53], [69, 70, 71, 72, 73, 74]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 0⟩], ⟨0, 80568⟩⟩, [54, 55, 56], [69, 70, 71, 72, 73, 74]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 46⟩], ⟨0, 132456⟩⟩, [57, 58, 59, 60, 61, 62], [69, 70, 71, 72, 73, 74]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨46, 0⟩], ⟨37056, 0⟩⟩, [63, 64, 65, 66, 67, 68], [69, 70, 71, 72, 73, 74]⟩,
      ⟨⟨![⟨132, 0⟩, ⟨135, 0⟩, ⟨135, 0⟩, ⟨138, 0⟩, ⟨92, 0⟩], ⟨366456, 0⟩⟩, [69], [70]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨50208, 0⟩⟩, [69, 70], [71, 72]⟩,
      ⟨⟨![⟨0, 67⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 69⟩, ⟨0, 46⟩], ⟨0, 158124⟩⟩, [69, 70, 71], [72, 73, 74]⟩,
      ⟨⟨![⟨0, 132⟩, ⟨0, 135⟩, ⟨0, 135⟩, ⟨0, 138⟩, ⟨0, 92⟩], ⟨0, 366456⟩⟩, [71, 72], [73, 74]⟩,
      ⟨⟨![⟨0, 201⟩, ⟨0, 135⟩, ⟨0, 135⟩, ⟨0, 207⟩, ⟨0, 92⟩], ⟨0, 443460⟩⟩, [73], [74]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 12, 13, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [12, 13, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [13, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [0, 14, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [14, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [21, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [22, 23, 23, 21, 21, 24, 24, 24, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [23, 23, 21, 21, 24, 24, 24, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [21, 25, 25, 24, 24, 24, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [25, 25, 24, 24, 24, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [26, 24, 24, 24, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [24, 24, 24, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [27, 27, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [28, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [29, 30, 31, 31, 31, 32, 32, 32, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [30, 31, 31, 31, 32, 32, 32, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [31, 31, 31, 32, 32, 32, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [36, 36, 37, 37, 37, 38, 38, 38, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [25, 37, 37, 37, 38, 38, 38, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [37, 37, 37, 38, 38, 38, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [39, 40, 41, 41, 41, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [40, 41, 41, 41, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [41, 41, 41, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [42, 42, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [25, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [43, 44, 45, 45, 45, 45, 45, 45, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [44, 45, 45, 45, 45, 45, 45, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [45, 45, 45, 45, 45, 45, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [48, 49, 49, 50, 50, 51, 51, 51, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [49, 49, 50, 50, 51, 51, 51, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [50, 25, 25, 51, 51, 51, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [25, 25, 51, 51, 51, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [52, 51, 51, 51, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [51, 51, 51, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [53, 53, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [27, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [1, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 54, 54, 54, 54, 54, 54], [3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 54, 54, 54, 54, 54, 54], [12, 13, 13, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 54, 54, 54, 54, 54, 54], [13, 13, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 54, 54, 54, 54, 54, 54], [14, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 54, 54, 54, 54, 54, 54], [5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 54, 54, 54, 54, 54, 54], [15, 15, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 55, 55, 55, 55, 55, 55], [21, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 55, 55, 55, 55, 55, 55], [18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 55, 55, 55, 55, 55, 55], [30, 31, 32, 33, 33, 34, 34, 34, 34, 34, 34, 56, 56, 56, 56, 56, 56], [31, 32, 33, 33, 34, 34, 34, 34, 34, 34, 56, 56, 56, 56, 56, 56], [37, 38, 38, 34, 34, 34, 34, 34, 34, 56, 56, 56, 56, 56, 56], [41, 41, 34, 34, 34, 34, 34, 34, 56, 56, 56, 56, 56, 56], [42, 34, 34, 34, 34, 34, 34, 56, 56, 56, 56, 56, 56], [34, 34, 34, 34, 34, 34, 56, 56, 56, 56, 56, 56], [44, 45, 45, 46, 46, 57, 57, 57, 57, 57, 57], [45, 45, 46, 46, 57, 57, 57, 57, 57, 57], [50, 51, 51, 57, 57, 57, 57, 57, 57], [51, 51, 57, 57, 57, 57, 57, 57], [53, 57, 57, 57, 57, 57, 57], [57, 57, 57, 57, 57, 57], [58, 59, 59, 60, 60], [59, 59, 60, 60], [60, 61, 61], [61, 61], [62], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0290 w150MassD6Chunk0290_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0291 w150MassD6Chunk0291_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0291 w150MassD6Chunk0291_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0291 w150MassD6Chunk0291_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0291 w150MassD6Chunk0291_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0291 w150MassD6Chunk0291_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0291 w150MassD6Chunk0291_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0291 w150MassD6Chunk0291_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0291 w150MassD6Chunk0291_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0291 w150MassD6Chunk0291_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0291 w150MassD6Chunk0291_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0291 w150MassD6Chunk0291_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0292 w150MassD6Chunk0292_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0292 w150MassD6Chunk0292_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0292 w150MassD6Chunk0292_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0292 w150MassD6Chunk0292_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0292 w150MassD6Chunk0292_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0292 w150MassD6Chunk0292_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0292 w150MassD6Chunk0292_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0292 w150MassD6Chunk0292_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0292 w150MassD6Chunk0292_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0292 w150MassD6Chunk0292_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0292 w150MassD6Chunk0292_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0293 w150MassD6Chunk0293_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0294 w150MassD6Chunk0294_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0294 w150MassD6Chunk0294_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0294 w150MassD6Chunk0294_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0294 w150MassD6Chunk0294_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0294 w150MassD6Chunk0294_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0294 w150MassD6Chunk0294_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0294 w150MassD6Chunk0294_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0294 w150MassD6Chunk0294_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0294 w150MassD6Chunk0294_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0294 w150MassD6Chunk0294_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0294 w150MassD6Chunk0294_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901348455975827241599846784718215243081635886057168666512247967659068812911863700389888⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0220Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10440, 11304, 12432, 13296, 13968, 14160], 21⟩, [⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 9, 6, 4], ![0, 1, 2, 9, 7, 4], ![0, 1, 10, 11, 8, 5], ![0, 1, 10, 7, 8, 5], ![0, 1, 10, 7, 4, 5], ![0, 1, 12, 9, 6, 4], ![0, 1, 12, 9, 7, 4], ![0, 1, 12, 10, 7, 4], ![0, 13, 1, 2, 3, 5], ![0, 13, 1, 2, 8, 5], ![0, 13, 1, 11, 8, 5], ![0, 13, 14, 2, 3, 5], ![0, 13, 14, 2, 8, 5], ![0, 13, 14, 15, 3, 5], ![0, 16, 10, 11, 8, 5], ![0, 16, 10, 7, 8, 5], ![0, 16, 10, 7, 4, 5], ![0, 16, 13, 11, 8, 5], ![0, 16, 13, 14, 8, 5], ![0, 16, 13, 14, 15, 5], ![0, 16, 17, 7, 8, 5], ![0, 16, 17, 7, 4, 5], ![0, 16, 17, 14, 8, 5], ![0, 16, 17, 14, 15, 5], ![0, 16, 17, 18, 4, 5], ![0, 16, 17, 18, 15, 5], ![0, 19, 2, 3, 4, 5], ![0, 19, 2, 3, 6, 4], ![0, 19, 2, 7, 8, 5], ![0, 19, 2, 7, 4, 5], ![0, 19, 2, 9, 6, 4], ![0, 19, 2, 9, 7, 4], ![0, 19, 14, 2, 3, 5], ![0, 19, 14, 2, 8, 5], ![0, 19, 14, 15, 3, 5], ![0, 19, 17, 7, 8, 5], ![0, 19, 17, 7, 4, 5], ![0, 19, 17, 14, 8, 5], ![0, 19, 17, 14, 15, 5], ![0, 19, 17, 18, 4, 5], ![0, 19, 17, 18, 15, 5], ![0, 19, 20, 3, 4, 5], ![0, 19, 20, 3, 6, 4], ![0, 19, 20, 15, 3, 5], ![0, 19, 20, 18, 4, 5], ![0, 19, 20, 18, 15, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨9912, 0⟩⟩, [0, 2, 3, 6, 7, 8, 30, 32, 33, 45], [1, 4, 5, 9, 10, 11, 31, 34, 35, 46]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 44⟩, ⟨0, 44⟩], ⟨0, 127728⟩⟩, [0, 1, 30, 31], [2, 3, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨11040, 0⟩⟩, [0, 1, 30, 31], [4, 5, 34, 35]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 63864⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨5520, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1128⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 45, 46], [12, 13, 14, 15, 16, 17, 36, 37, 38, 47]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 10572⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 45, 46], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 39, 40, 41, 42, 43, 44, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 10140⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨88, 0⟩, ⟨85, 0⟩, ⟨66, 0⟩, ⟨66, 0⟩], ⟨214716, 0⟩⟩, [2, 7, 32], [3, 8, 33]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 41⟩, ⟨0, 39⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 117816⟩⟩, [4, 9, 34], [5, 10, 35]⟩,
      ⟨⟨![⟨126, 0⟩, ⟨173, 0⟩, ⟨173, 0⟩, ⟨132, 0⟩, ⟨132, 0⟩], ⟨429432, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 117816⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 38484⟩⟩, [12, 15, 36], [13, 16, 37]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 44⟩, ⟨0, 44⟩], ⟨0, 76968⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨0, 12⟩], ⟨0, 55248⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [12, 13, 14, 15, 16, 17, 36, 37, 38, 47], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 39, 40, 41, 42, 43, 44, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 3372⟩⟩, [12, 13, 14, 15, 16, 17], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 22⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 27624⟩⟩, [15, 16, 36, 37], [17, 38]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 35736⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨6060, 0⟩⟩, [18, 19, 20, 24, 25, 28, 39, 40, 43, 48], [21, 22, 23, 26, 27, 29, 41, 42, 44, 49]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨41, 0⟩, ⟨0, 4⟩], ⟨35172, 0⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨18, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩, ⟨18, 0⟩], ⟨53292, 0⟩⟩, [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 17868⟩⟩, [19, 24, 39], [20, 25, 40]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨44, 0⟩, ⟨44, 0⟩], ⟨76968, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 40⟩], ⟨0, 29676⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨22, 0⟩, ⟨22, 0⟩], ⟨38484, 0⟩⟩, [22, 26, 41], [23, 27, 42]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨41, 0⟩, ⟨0, 4⟩], ⟨35172, 0⟩⟩, [24, 25, 39, 40], [28, 29, 43, 44]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨3, 0⟩, ⟨0, 40⟩], ⟨0, 29676⟩⟩, [26, 27, 41, 42], [28, 29, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 12⟩], ⟨0, 20280⟩⟩, [30, 31, 32, 33, 34, 35], [45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 12⟩], ⟨0, 6744⟩⟩, [36, 37, 38], [45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨38, 0⟩, ⟨36, 0⟩], ⟨106584, 0⟩⟩, [39, 40, 41, 42, 43, 44], [45, 46, 47, 48, 49]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 0, 0, 0, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 0, 0, 0, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 0, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [12, 17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [18, 18, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 23, 24, 24, 24, 24, 24, 24, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 24, 24, 24, 24, 24, 24, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [24, 24, 24, 24, 24, 24, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 19, 19, 26, 26, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [19, 19, 26, 26, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 27, 27, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [27, 27, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [0, 1, 1, 2, 2, 5, 5, 5, 6, 6, 6, 6, 6, 6, 28, 28, 28, 28, 28], [1, 1, 2, 2, 5, 5, 5, 6, 6, 6, 6, 6, 6, 28, 28, 28, 28, 28], [8, 0, 0, 5, 5, 5, 6, 6, 6, 6, 6, 6, 28, 28, 28, 28, 28], [0, 0, 5, 5, 5, 6, 6, 6, 6, 6, 6, 28, 28, 28, 28, 28], [9, 5, 5, 5, 6, 6, 6, 6, 6, 6, 28, 28, 28, 28, 28], [5, 5, 5, 6, 6, 6, 6, 6, 6, 28, 28, 28, 28, 28], [12, 17, 15, 15, 15, 15, 15, 15, 29, 29, 29, 29, 29], [17, 15, 15, 15, 15, 15, 15, 29, 29, 29, 29, 29], [15, 15, 15, 15, 15, 15, 29, 29, 29, 29, 29], [22, 19, 19, 26, 26, 30, 30, 30, 30, 30], [19, 19, 26, 26, 30, 30, 30, 30, 30], [25, 27, 27, 30, 30, 30, 30, 30], [27, 27, 30, 30, 30, 30, 30], [19, 30, 30, 30, 30, 30], [30, 30, 30, 30, 30], [0, 5, 6, 6], [5, 6, 6], [15, 15], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901348455975827241599846784718215243084558889331830472348655298638875151283041974878208⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_misc : w150D6Packet0220Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_vertices01 : sliceAll w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_vertices02 : sliceAll w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_vertices03 : sliceAll w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_vertices04 : sliceAll w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_vertices05 : sliceAll w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_vertices06 : sliceAll w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 20 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_vertices_all : sliceLedger w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0220_vertices01, w150D6Packet0220_vertices02, w150D6Packet0220_vertices03, w150D6Packet0220_vertices04, w150D6Packet0220_vertices05, w150D6Packet0220_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_vertices_all_standard : sliceLedger w150D6Packet0220Packet.geometry.vertices (w150D6Packet0220Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0220_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_planes01 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_planes02 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_planes03 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_planes04 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_planes05 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_planes06 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_planes07 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_planes08 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_planes09 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_planes10 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_planes11 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 30 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_planes_all : sliceLedger w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0220_planes01, w150D6Packet0220_planes02, w150D6Packet0220_planes03, w150D6Packet0220_planes04, w150D6Packet0220_planes05, w150D6Packet0220_planes06, w150D6Packet0220_planes07, w150D6Packet0220_planes08, w150D6Packet0220_planes09, w150D6Packet0220_planes10, w150D6Packet0220_planes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs01 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs02 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs03 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs04 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs05 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs06 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs07 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs08 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs09 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs10 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs11 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs12 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs13 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 48 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_pairs_all : sliceLedger (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0220_pairs01, w150D6Packet0220_pairs02, w150D6Packet0220_pairs03, w150D6Packet0220_pairs04, w150D6Packet0220_pairs05, w150D6Packet0220_pairs06, w150D6Packet0220_pairs07, w150D6Packet0220_pairs08, w150D6Packet0220_pairs09, w150D6Packet0220_pairs10, w150D6Packet0220_pairs11, w150D6Packet0220_pairs12, w150D6Packet0220_pairs13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes01 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes02 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes03 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes04 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes05 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes06 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes07 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes08 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes09 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes10 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes11 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes12 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes13 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes14 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes15 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes16 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes17 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volumes_all : sliceLedger (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0220_volumes01, w150D6Packet0220_volumes02, w150D6Packet0220_volumes03, w150D6Packet0220_volumes04, w150D6Packet0220_volumes05, w150D6Packet0220_volumes06, w150D6Packet0220_volumes07, w150D6Packet0220_volumes08, w150D6Packet0220_volumes09, w150D6Packet0220_volumes10, w150D6Packet0220_volumes11, w150D6Packet0220_volumes12, w150D6Packet0220_volumes13, w150D6Packet0220_volumes14, w150D6Packet0220_volumes15, w150D6Packet0220_volumes16, w150D6Packet0220_volumes17] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0220 : List (ChamberPacket 5) := [w150D6Packet0220Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_checked : w150D6Packet0220.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0220_misc w150D6Packet0220_vertices_all_standard w150D6Packet0220_planes_all w150D6Packet0220_pairs_all w150D6Packet0220_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0220_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0220) 32651735040000000000000 66445056000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0221Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12108, 12840, 14064, 15228, 15984, 16176], 24⟩, [⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 4, 5, 9], ![0, 1, 8, 4, 10, 9], ![0, 1, 8, 11, 6, 5], ![0, 1, 8, 11, 5, 9], ![0, 1, 7, 4, 5, 9], ![0, 1, 7, 4, 10, 9], ![0, 1, 7, 12, 10, 9], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 15, 6, 5], ![0, 13, 14, 15, 16, 5], ![0, 13, 14, 17, 4, 5], ![0, 13, 14, 17, 16, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 4, 5], ![0, 13, 18, 17, 4, 5], ![0, 13, 18, 17, 16, 5], ![0, 13, 18, 7, 4, 5], ![0, 18, 7, 4, 5, 9], ![0, 18, 7, 4, 10, 9], ![0, 18, 7, 12, 10, 9], ![0, 18, 19, 12, 10, 9], ![0, 18, 19, 20, 10, 9], ![0, 18, 19, 20, 21, 9], ![0, 18, 17, 4, 5, 9], ![0, 18, 17, 4, 10, 9], ![0, 18, 17, 16, 5, 9], ![0, 18, 17, 16, 21, 9], ![0, 18, 17, 20, 10, 9], ![0, 18, 17, 20, 21, 9], ![0, 22, 14, 3, 4, 5], ![0, 22, 14, 3, 6, 5], ![0, 22, 14, 15, 6, 5], ![0, 22, 14, 15, 16, 5], ![0, 22, 14, 17, 4, 5], ![0, 22, 14, 17, 16, 5], ![0, 22, 8, 3, 4, 5], ![0, 22, 8, 3, 6, 5], ![0, 22, 8, 4, 5, 9], ![0, 22, 8, 4, 10, 9], ![0, 22, 8, 11, 6, 5], ![0, 22, 8, 11, 5, 9], ![0, 22, 23, 15, 6, 5], ![0, 22, 23, 15, 16, 5], ![0, 22, 23, 11, 6, 5], ![0, 22, 23, 11, 5, 9], ![0, 22, 23, 16, 5, 9], ![0, 22, 23, 16, 21, 9], ![0, 22, 17, 4, 5, 9], ![0, 22, 17, 4, 10, 9], ![0, 22, 17, 16, 5, 9], ![0, 22, 17, 16, 21, 9], ![0, 22, 17, 20, 10, 9], ![0, 22, 17, 20, 21, 9]], [
      ⟨⟨![⟨35, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨106104, 0⟩⟩, [0, 3, 12, 18, 36, 42], [1, 4, 13, 19, 37, 43]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 106104⟩⟩, [0, 1, 18, 19], [2, 20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩], ⟨8760, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 8112⟩⟩, [0, 1, 2, 3, 4, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 36, 37, 38, 39, 40, 41, 42, 43, 46, 48, 49, 50], [5, 6, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 44, 45, 47, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 36, 37, 38, 42, 43, 44, 45, 46, 47, 48, 50, 51], [15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 40, 41, 49, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨24720, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨13, 0⟩], ⟨8760, 0⟩⟩, [3, 4, 42, 43], [7, 8, 46, 47]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 43⟩, ⟨0, 41⟩], ⟨0, 122328⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨0, 129⟩, ⟨0, 123⟩, ⟨0, 129⟩, ⟨0, 86⟩], ⟨0, 342120⟩⟩, [5, 9, 24, 30, 44, 54], [6, 10, 25, 31, 45, 55]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩], ⟨122328, 0⟩⟩, [5, 6, 44, 45], [7, 8, 46, 47]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨0, 126⟩, ⟨0, 126⟩, ⟨0, 129⟩, ⟨0, 86⟩], ⟨0, 342120⟩⟩, [9, 10, 24, 25], [11, 26]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨22440, 0⟩⟩, [12, 13, 36, 37], [14, 15, 38, 39]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 22440⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 99132⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩], ⟨9900, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 34⟩, ⟨0, 32⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 99132⟩⟩, [14, 15, 38, 39], [16, 17, 40, 41]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 37⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [16, 21, 40], [17, 22, 41]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨45756, 0⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 19572⟩⟩, [24, 25, 26, 30, 31, 32, 52, 54, 55, 56], [27, 28, 29, 33, 34, 35, 53, 57, 58, 59]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 27⟩, ⟨0, 27⟩, ⟨12, 0⟩, ⟨8, 0⟩], ⟨0, 13308⟩⟩, [24, 25, 26], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨115356, 0⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [27], [28, 29]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨117, 0⟩, ⟨117, 0⟩, ⟨123, 0⟩, ⟨82, 0⟩], ⟨322548, 0⟩⟩, [27, 28, 29], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [28, 34, 58], [29, 35, 59]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 25⟩, ⟨0, 29⟩, ⟨12, 0⟩, ⟨8, 0⟩], ⟨0, 13308⟩⟩, [30, 31, 54, 55], [32, 33, 56, 57]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 120⟩, ⟨0, 114⟩, ⟨0, 123⟩, ⟨0, 82⟩], ⟨0, 322548⟩⟩, [32, 33, 56, 57], [34, 35, 58, 59]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1140⟩⟩, [36, 37, 38, 39, 40, 41, 48, 49], [42, 43, 44, 45, 46, 47, 50, 51]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨13, 0⟩], ⟨9900, 0⟩⟩, [36, 37, 38, 39, 40, 41], [48, 49, 50, 51, 52, 53]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨24720, 0⟩⟩, [42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 40⟩, ⟨0, 38⟩, ⟨0, 41⟩, ⟨0, 39⟩], ⟨0, 115356⟩⟩, [48, 49, 50, 51, 52, 53], [54, 55, 56, 57, 58, 59]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 3, 3, 7, 7, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 7, 7, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 10, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 12, 12, 5, 5, 13, 13, 13, 14, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [12, 12, 5, 5, 13, 13, 13, 14, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [5, 16, 16, 13, 13, 13, 14, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 16, 13, 13, 13, 14, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 13, 13, 13, 14, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 13, 13, 14, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [0, 1, 5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [1, 5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 18, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [18, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [9, 11, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [11, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 22, 23, 23, 23, 23, 23, 23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [24, 23, 23, 23, 23, 23, 23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 23, 23, 23, 23, 23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [9, 25, 25, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 25, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [19, 26, 26, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [26, 26, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [24, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [0, 12, 12, 5, 5, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 3, 3, 3, 3, 3, 3], [12, 12, 5, 5, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 3, 3, 3, 3, 3, 3], [5, 16, 16, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 3, 3, 3, 3, 3, 3], [16, 16, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 3, 3, 3, 3, 3, 3], [17, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 3, 3, 3, 3, 3, 3], [27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 3, 3, 3, 3, 3, 3], [0, 3, 3, 7, 7, 29, 29, 29, 29, 29, 29, 5, 5, 5, 5, 5, 5], [3, 3, 7, 7, 29, 29, 29, 29, 29, 29, 5, 5, 5, 5, 5, 5], [9, 10, 10, 29, 29, 29, 29, 29, 29, 5, 5, 5, 5, 5, 5], [10, 10, 29, 29, 29, 29, 29, 29, 5, 5, 5, 5, 5, 5], [3, 29, 29, 29, 29, 29, 29, 5, 5, 5, 5, 5, 5], [29, 29, 29, 29, 29, 29, 5, 5, 5, 5, 5, 5], [5, 27, 27, 3, 3, 30, 30, 30, 30, 30, 30], [27, 27, 3, 3, 30, 30, 30, 30, 30, 30], [3, 5, 5, 30, 30, 30, 30, 30, 30], [5, 5, 30, 30, 30, 30, 30, 30], [19, 30, 30, 30, 30, 30, 30], [30, 30, 30, 30, 30, 30], [9, 25, 25, 19, 19], [25, 25, 19, 19], [19, 26, 26], [26, 26], [24], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0300 w150MassD6Chunk0300_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0300 w150MassD6Chunk0300_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0300 w150MassD6Chunk0300_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0300 w150MassD6Chunk0300_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0300 w150MassD6Chunk0300_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0300 w150MassD6Chunk0300_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0300 w150MassD6Chunk0300_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0300 w150MassD6Chunk0300_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0300 w150MassD6Chunk0300_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0300 w150MassD6Chunk0300_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0300 w150MassD6Chunk0300_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0301 w150MassD6Chunk0301_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0301 w150MassD6Chunk0301_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0301 w150MassD6Chunk0301_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0301 w150MassD6Chunk0301_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0301 w150MassD6Chunk0301_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0301 w150MassD6Chunk0301_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0301 w150MassD6Chunk0301_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0301 w150MassD6Chunk0301_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0301 w150MassD6Chunk0301_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0301 w150MassD6Chunk0301_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0301 w150MassD6Chunk0301_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0302 w150MassD6Chunk0302_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0302 w150MassD6Chunk0302_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0302 w150MassD6Chunk0302_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0302 w150MassD6Chunk0302_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0302 w150MassD6Chunk0302_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0302 w150MassD6Chunk0302_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0302 w150MassD6Chunk0302_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0302 w150MassD6Chunk0302_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0302 w150MassD6Chunk0302_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0302 w150MassD6Chunk0302_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0302 w150MassD6Chunk0302_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0303 w150MassD6Chunk0303_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0303 w150MassD6Chunk0303_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0303 w150MassD6Chunk0303_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0303 w150MassD6Chunk0303_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0303 w150MassD6Chunk0303_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0303 w150MassD6Chunk0303_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0303 w150MassD6Chunk0303_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0303 w150MassD6Chunk0303_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0303 w150MassD6Chunk0303_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0303 w150MassD6Chunk0303_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0303 w150MassD6Chunk0303_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0304 w150MassD6Chunk0304_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0304 w150MassD6Chunk0304_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0304 w150MassD6Chunk0304_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0304 w150MassD6Chunk0304_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0304 w150MassD6Chunk0304_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0304 w150MassD6Chunk0304_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0304 w150MassD6Chunk0304_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0304 w150MassD6Chunk0304_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0304 w150MassD6Chunk0304_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0304 w150MassD6Chunk0304_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0304 w150MassD6Chunk0304_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0305 w150MassD6Chunk0305_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0305 w150MassD6Chunk0305_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901348455975827241599846784718215243084558175707984119368873225820918955210660871405568⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0222 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4620, 4880, 6560, 6580, 6620, 6740], 10⟩, [⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 2, 3, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5196, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5196⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6312⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0305 w150MassD6Chunk0305_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0305 w150MassD6Chunk0305_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0305 w150MassD6Chunk0305_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0305 w150MassD6Chunk0305_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0305 w150MassD6Chunk0305_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901348455975827238148973611310379145893484593390984361440278148741670833448872774205440⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0222_fast : w150D6Packet0222.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0222_checked : w150D6Packet0222.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0222_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0222_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0222) 32651735040000000000000 97228800 = true := by decide +kernel

end Goldbach.DS7.Finite

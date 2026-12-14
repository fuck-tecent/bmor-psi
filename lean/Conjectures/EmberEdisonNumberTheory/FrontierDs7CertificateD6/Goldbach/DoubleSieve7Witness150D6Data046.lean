import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data020

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data046 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0016Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7632, 9168, 9744, 10032, 10368, 10656], 16⟩, [⟨![456, 608, 608, 608, 660, 660], 1⟩, ⟨![480, 600, 600, 600, 660, 660], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![456, 604, 604, 604, 660, 672], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![508, 608, 608, 608, 608, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 11, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 14, 6, 7, 5], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 10, 11, 4, 5]], [
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨12, 0⟩, ⟨9, 0⟩], ⟨33300, 0⟩⟩, [0, 8], [1, 2, 9, 10]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 14⟩, ⟨0, 9⟩], ⟨0, 33300⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 8, 9, 10, 11, 13, 14], [4, 5, 6, 7, 12, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨30096, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 11100⟩⟩, [1, 9, 13], [2, 10, 14]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 15372⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨16, 0⟩, ⟨13, 0⟩], ⟨41412, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 15372⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨5124, 0⟩⟩, [6, 15, 18], [7, 16, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨30096, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 10032⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 13⟩], ⟨0, 41412⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 13⟩], ⟨0, 41412⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 9, 9, 9, 9, 9, 9, 2, 2, 2], [4, 9, 9, 9, 9, 9, 9, 2, 2, 2], [9, 9, 9, 9, 9, 9, 2, 2, 2], [2, 10, 10, 11, 11, 12, 12, 12], [10, 10, 11, 11, 12, 12, 12], [4, 2, 2, 12, 12, 12], [2, 2, 12, 12, 12], [8, 12, 12, 12], [12, 12, 12], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558723664997312469583100113538072042233939919591561136188881735935508196014392120180736⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_misc : w150D6Packet0016Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_vertices01 : sliceAll w150D6Packet0016Packet.geometry.vertices (fastVertexTest w150D6Packet0016Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_vertices02 : sliceAll w150D6Packet0016Packet.geometry.vertices (fastVertexTest w150D6Packet0016Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_vertices03 : sliceAll w150D6Packet0016Packet.geometry.vertices (fastVertexTest w150D6Packet0016Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_vertices04 : sliceAll w150D6Packet0016Packet.geometry.vertices (fastVertexTest w150D6Packet0016Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_vertices_all : sliceLedger w150D6Packet0016Packet.geometry.vertices (fastVertexTest w150D6Packet0016Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0016_vertices01, w150D6Packet0016_vertices02, w150D6Packet0016_vertices03, w150D6Packet0016_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_vertices_all_standard : sliceLedger w150D6Packet0016Packet.geometry.vertices (w150D6Packet0016Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0016_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_planes01 : sliceAll w150D6Packet0016Packet.geometry.planes (fun G => G.check w150D6Packet0016Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_planes02 : sliceAll w150D6Packet0016Packet.geometry.planes (fun G => G.check w150D6Packet0016Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_planes03 : sliceAll w150D6Packet0016Packet.geometry.planes (fun G => G.check w150D6Packet0016Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_planes04 : sliceAll w150D6Packet0016Packet.geometry.planes (fun G => G.check w150D6Packet0016Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_planes05 : sliceAll w150D6Packet0016Packet.geometry.planes (fun G => G.check w150D6Packet0016Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_planes_all : sliceLedger w150D6Packet0016Packet.geometry.planes (fun G => G.check w150D6Packet0016Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0016_planes01, w150D6Packet0016_planes02, w150D6Packet0016_planes03, w150D6Packet0016_planes04, w150D6Packet0016_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_pairs01 : sliceAll (List.range w150D6Packet0016Packet.geometry.faces.length) w150D6Packet0016Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_pairs02 : sliceAll (List.range w150D6Packet0016Packet.geometry.faces.length) w150D6Packet0016Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_pairs03 : sliceAll (List.range w150D6Packet0016Packet.geometry.faces.length) w150D6Packet0016Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_pairs04 : sliceAll (List.range w150D6Packet0016Packet.geometry.faces.length) w150D6Packet0016Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_pairs05 : sliceAll (List.range w150D6Packet0016Packet.geometry.faces.length) w150D6Packet0016Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_pairs_all : sliceLedger (List.range w150D6Packet0016Packet.geometry.faces.length) w150D6Packet0016Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0016_pairs01, w150D6Packet0016_pairs02, w150D6Packet0016_pairs03, w150D6Packet0016_pairs04, w150D6Packet0016_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_volumes01 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_volumes02 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_volumes03 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_volumes04 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_volumes05 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_volumes06 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_volumes07 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_volumes_all : sliceLedger (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0016_volumes01, w150D6Packet0016_volumes02, w150D6Packet0016_volumes03, w150D6Packet0016_volumes04, w150D6Packet0016_volumes05, w150D6Packet0016_volumes06, w150D6Packet0016_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0016 : List (ChamberPacket 5) := [w150D6Packet0016Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_checked : w150D6Packet0016.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0016_misc w150D6Packet0016_vertices_all_standard w150D6Packet0016_planes_all w150D6Packet0016_pairs_all w150D6Packet0016_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0016_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0016) 32651735040000000000000 321211008000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0017 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4950, 5748, 6000, 6126, 6516, 6660], 10⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![480, 600, 600, 600, 660, 660], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨9, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨29952, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨14, 0⟩, ⟨9, 0⟩], ⟨33300, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨12, 0⟩, ⟨9, 0⟩], ⟨33300, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨11100, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558723664997312469583100113550626245704713281119232715035297068767712897896120934465536⟩,
  ⟨⟨⟨![5300, 5420, 5660, 6420, 6540, 6660], 10⟩, [⟨![540, 540, 540, 660, 660, 660], 1⟩, ⟨![536, 536, 536, 660, 660, 672], 1⟩, ⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![558, 558, 558, 633, 633, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 2, 4, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨9900, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩, ⟨7, 0⟩], ⟨29700, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨32340, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 32340⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨11, by decide⟩],
    161390602950985728260060282036213558723664997312469798727030741997085471622732452363378064860034762187345488119831986176⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0017_fast : w150D6Packet0017.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0017_checked : w150D6Packet0017.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0017_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0017_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0017) 32651735040000000000000 315742147200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0018Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8712, 10080, 10944, 11484, 11592, 11988], 18⟩, [⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![508, 608, 608, 608, 608, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 8, 9, 6, 7], ![0, 1, 8, 9, 10, 7], ![0, 1, 8, 5, 6, 7], ![0, 1, 11, 12, 2, 7], ![0, 1, 11, 12, 10, 7], ![0, 1, 11, 2, 4, 5], ![0, 1, 11, 2, 5, 7], ![0, 1, 11, 8, 10, 7], ![0, 1, 11, 8, 5, 7], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 5, 6], ![0, 13, 2, 5, 6, 7], ![0, 13, 14, 2, 3, 6], ![0, 13, 14, 2, 6, 7], ![0, 13, 14, 15, 2, 7], ![0, 16, 14, 2, 3, 6], ![0, 16, 14, 2, 6, 7], ![0, 16, 14, 15, 2, 7], ![0, 16, 1, 2, 3, 6], ![0, 16, 1, 2, 6, 7], ![0, 16, 1, 12, 2, 7], ![0, 16, 1, 12, 10, 7], ![0, 16, 1, 9, 6, 7], ![0, 16, 1, 9, 10, 7], ![0, 16, 17, 12, 2, 7], ![0, 16, 17, 12, 10, 7], ![0, 16, 17, 15, 2, 7]], [
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨0, 11⟩, ⟨24, 0⟩], ⟨27864, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨36240, 0⟩⟩, [0, 1, 8, 21], [2, 9, 22]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [0, 1, 2, 6, 8, 9, 21, 22, 23, 27], [3, 4, 5, 7, 10, 11, 24, 25, 26, 28]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨44616, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 27, 28], [12, 13, 14, 15, 16, 17, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨27864, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨11100, 0⟩⟩, [3, 25], [4, 26]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 22⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 18⟩], ⟨0, 54324⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨12276, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 11⟩], ⟨0, 36240⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 13380⟩⟩, [6, 7, 23, 24], [10, 11, 25, 26]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 11100⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨0, 3⟩], ⟨0, 16488⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 3⟩], ⟨0, 16488⟩⟩, [12, 13, 15, 18], [14, 16, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩], ⟨0, 16488⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨40296, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩], ⟨0, 16488⟩⟩, [15, 16, 18, 19], [17, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨40296, 0⟩⟩, [18, 19, 20], [27, 28, 29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩], ⟨36240, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨27864, 0⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 9, 9, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18], [16, 17, 17, 17, 17, 17, 17, 18, 18, 18], [17, 17, 17, 17, 17, 17, 18, 18, 18], [1, 19, 19, 2, 2, 20, 20, 20], [19, 19, 2, 2, 20, 20, 20], [2, 10, 10, 20, 20, 20], [10, 10, 20, 20, 20], [6, 20, 20, 20], [20, 20, 20], [2, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0011 w150MassD6Chunk0011_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0012 w150MassD6Chunk0012_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558723664997312469583047457392237763640590960577719300972722288387807921458764964691968⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_misc : w150D6Packet0018Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_vertices01 : sliceAll w150D6Packet0018Packet.geometry.vertices (fastVertexTest w150D6Packet0018Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_vertices02 : sliceAll w150D6Packet0018Packet.geometry.vertices (fastVertexTest w150D6Packet0018Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_vertices03 : sliceAll w150D6Packet0018Packet.geometry.vertices (fastVertexTest w150D6Packet0018Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_vertices04 : sliceAll w150D6Packet0018Packet.geometry.vertices (fastVertexTest w150D6Packet0018Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_vertices05 : sliceAll w150D6Packet0018Packet.geometry.vertices (fastVertexTest w150D6Packet0018Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_vertices_all : sliceLedger w150D6Packet0018Packet.geometry.vertices (fastVertexTest w150D6Packet0018Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0018_vertices01, w150D6Packet0018_vertices02, w150D6Packet0018_vertices03, w150D6Packet0018_vertices04, w150D6Packet0018_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_vertices_all_standard : sliceLedger w150D6Packet0018Packet.geometry.vertices (w150D6Packet0018Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0018_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_planes01 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_planes02 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_planes03 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_planes04 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_planes05 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_planes06 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_planes07 : sliceAll w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_planes_all : sliceLedger w150D6Packet0018Packet.geometry.planes (fun G => G.check w150D6Packet0018Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0018_planes01, w150D6Packet0018_planes02, w150D6Packet0018_planes03, w150D6Packet0018_planes04, w150D6Packet0018_planes05, w150D6Packet0018_planes06, w150D6Packet0018_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_pairs01 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_pairs02 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_pairs03 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_pairs04 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_pairs05 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_pairs06 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_pairs07 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_pairs08 : sliceAll (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_pairs_all : sliceLedger (List.range w150D6Packet0018Packet.geometry.faces.length) w150D6Packet0018Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0018_pairs01, w150D6Packet0018_pairs02, w150D6Packet0018_pairs03, w150D6Packet0018_pairs04, w150D6Packet0018_pairs05, w150D6Packet0018_pairs06, w150D6Packet0018_pairs07, w150D6Packet0018_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_volumes01 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_volumes02 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_volumes03 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_volumes04 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_volumes05 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_volumes06 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_volumes07 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_volumes08 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_volumes09 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_volumes10 : sliceAll (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_volumes_all : sliceLedger (List.finRange w150D6Packet0018Packet.masses.length) (w150D6Packet0018Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0018_volumes01, w150D6Packet0018_volumes02, w150D6Packet0018_volumes03, w150D6Packet0018_volumes04, w150D6Packet0018_volumes05, w150D6Packet0018_volumes06, w150D6Packet0018_volumes07, w150D6Packet0018_volumes08, w150D6Packet0018_volumes09, w150D6Packet0018_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0018 : List (ChamberPacket 5) := [w150D6Packet0018Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_checked : w150D6Packet0018.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0018_misc w150D6Packet0018_vertices_all_standard w150D6Packet0018_planes_all w150D6Packet0018_pairs_all w150D6Packet0018_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0018_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0018) 32651735040000000000000 182424960000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0019Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8034, 9012, 9552, 9966, 10380, 10656], 16⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 3], ![0, 1, 8, 2, 6, 7], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 3, 4], ![0, 9, 2, 6, 7, 3], ![0, 9, 13, 10, 12, 5], ![0, 9, 13, 10, 3, 5], ![0, 9, 13, 2, 3, 5], ![0, 9, 13, 2, 7, 3], ![0, 9, 13, 14, 12, 5], ![0, 9, 13, 14, 2, 5], ![0, 15, 8, 2, 6, 7], ![0, 15, 9, 2, 6, 7], ![0, 15, 9, 13, 14, 2], ![0, 15, 9, 13, 2, 7]], [
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨16488, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨18720, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨29952, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨16488, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨11100, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 22⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 18⟩], ⟨0, 54324⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 18⟩], ⟨0, 49860⟩⟩, [4, 5, 6, 10, 11, 14], [7, 8, 9, 12, 13, 15]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨12276, 0⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 286⟩, ⟨0, 286⟩, ⟨0, 169⟩, ⟨0, 207⟩], ⟨0, 630360⟩⟩, [7, 12], [8, 9, 13]⟩,
      ⟨⟨![⟨99, 0⟩, ⟨130, 0⟩, ⟨112, 0⟩, ⟨121, 0⟩, ⟨99, 0⟩], ⟨329472, 0⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 26⟩, ⟨0, 29⟩, ⟨0, 8⟩, ⟨0, 18⟩], ⟨0, 50148⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 11100⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨16740, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨130, 0⟩, ⟨130, 0⟩, ⟨121, 0⟩, ⟨99, 0⟩], ⟨349560, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨10, 0⟩], ⟨34008, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨10, 0⟩], ⟨34008, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 10⟩], ⟨0, 36240⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [13, 7, 7, 14, 14, 9, 9, 9, 9], [7, 7, 14, 14, 9, 9, 9, 9], [10, 15, 15, 9, 9, 9, 9], [15, 15, 9, 9, 9, 9], [7, 9, 9, 9, 9], [9, 9, 9, 9], [16, 16, 16], [17, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0013 w150MassD6Chunk0013_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0014 w150MassD6Chunk0014_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558723664997312469583047457404791967111364322105390879819137621220012623340493778976768⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_misc : w150D6Packet0019Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_vertices01 : sliceAll w150D6Packet0019Packet.geometry.vertices (fastVertexTest w150D6Packet0019Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_vertices02 : sliceAll w150D6Packet0019Packet.geometry.vertices (fastVertexTest w150D6Packet0019Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_vertices03 : sliceAll w150D6Packet0019Packet.geometry.vertices (fastVertexTest w150D6Packet0019Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_vertices04 : sliceAll w150D6Packet0019Packet.geometry.vertices (fastVertexTest w150D6Packet0019Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_vertices_all : sliceLedger w150D6Packet0019Packet.geometry.vertices (fastVertexTest w150D6Packet0019Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0019_vertices01, w150D6Packet0019_vertices02, w150D6Packet0019_vertices03, w150D6Packet0019_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_vertices_all_standard : sliceLedger w150D6Packet0019Packet.geometry.vertices (w150D6Packet0019Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0019_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_planes01 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_planes02 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_planes03 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_planes04 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_planes05 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_planes06 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_planes07 : sliceAll w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 18 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_planes_all : sliceLedger w150D6Packet0019Packet.geometry.planes (fun G => G.check w150D6Packet0019Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0019_planes01, w150D6Packet0019_planes02, w150D6Packet0019_planes03, w150D6Packet0019_planes04, w150D6Packet0019_planes05, w150D6Packet0019_planes06, w150D6Packet0019_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_pairs01 : sliceAll (List.range w150D6Packet0019Packet.geometry.faces.length) w150D6Packet0019Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_pairs02 : sliceAll (List.range w150D6Packet0019Packet.geometry.faces.length) w150D6Packet0019Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_pairs03 : sliceAll (List.range w150D6Packet0019Packet.geometry.faces.length) w150D6Packet0019Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_pairs04 : sliceAll (List.range w150D6Packet0019Packet.geometry.faces.length) w150D6Packet0019Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_pairs05 : sliceAll (List.range w150D6Packet0019Packet.geometry.faces.length) w150D6Packet0019Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_pairs_all : sliceLedger (List.range w150D6Packet0019Packet.geometry.faces.length) w150D6Packet0019Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0019_pairs01, w150D6Packet0019_pairs02, w150D6Packet0019_pairs03, w150D6Packet0019_pairs04, w150D6Packet0019_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_volumes01 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_volumes02 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_volumes03 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_volumes04 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_volumes05 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_volumes06 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_volumes07 : sliceAll (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_volumes_all : sliceLedger (List.finRange w150D6Packet0019Packet.masses.length) (w150D6Packet0019Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0019_volumes01, w150D6Packet0019_volumes02, w150D6Packet0019_volumes03, w150D6Packet0019_volumes04, w150D6Packet0019_volumes05, w150D6Packet0019_volumes06, w150D6Packet0019_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0019 : List (ChamberPacket 5) := [w150D6Packet0019Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_checked : w150D6Packet0019.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0019_misc w150D6Packet0019_vertices_all_standard w150D6Packet0019_planes_all w150D6Packet0019_pairs_all w150D6Packet0019_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0019_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0019) 32651735040000000000000 390604032000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0020 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6642, 7218, 7650, 8199, 8415, 8676], 13⟩, [⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 2], ![0, 1, 6, 7, 2, 5], ![0, 1, 6, 2, 4, 5], ![0, 9, 1, 6, 7, 5], ![0, 9, 1, 6, 4, 5], ![0, 9, 1, 3, 4, 5], ![0, 9, 10, 6, 7, 5], ![0, 9, 10, 6, 4, 5], ![0, 9, 10, 11, 7, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 9, 3, 4, 5], ![0, 12, 9, 10, 4, 5], ![0, 12, 9, 10, 11, 5]], [
      ⟨⟨![⟨11, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨39408, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1140⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 39408⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 41640⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 39408⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 21168⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 21168⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 6840⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 34848⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 13680⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨21168, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21168, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21168, 0⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 6, 7, 7, 7, 8, 8, 8, 8], [6, 7, 7, 7, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8], [5, 9, 8, 8, 8, 8], [9, 8, 8, 8, 8], [8, 8, 8, 8], [10, 10, 10], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558723664997312469583047457404791967114287325380052685655544952199818961711672053465088⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0020_fast : w150D6Packet0020.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0020_checked : w150D6Packet0020.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0020_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0020_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0020) 32651735040000000000000 366578524800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0021Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8340, 8742, 9258, 10173, 10431, 10656], 16⟩, [⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![558, 558, 558, 633, 633, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 2, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 9, 2, 4, 5], ![0, 13, 9, 11, 4, 5], ![0, 13, 9, 11, 12, 5], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 12, 5]], [
      ⟨⟨![⟨10, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩, ⟨8, 0⟩], ⟨30408, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 8, 9, 10, 14, 15, 18], [4, 5, 6, 7, 11, 12, 13, 16, 17, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨33048, 0⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨16524, 0⟩⟩, [2, 9, 14], [3, 10, 15]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 11⟩, ⟨0, 7⟩], ⟨0, 41976⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨7, 0⟩], ⟨26352, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [5, 11], [6, 7, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7812⟩⟩, [6, 12, 16], [7, 13, 17]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21480, 0⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨28992, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21480, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨10, 0⟩, ⟨8, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨28992, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 1, 1, 1, 9, 9, 9, 9, 9, 9], [4, 1, 1, 1, 9, 9, 9, 9, 9, 9], [1, 1, 1, 9, 9, 9, 9, 9, 9], [7, 7, 10, 10, 10, 10, 10, 10], [8, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10], [4, 1, 1, 11, 11], [1, 1, 11, 11], [8, 12, 12], [12, 12], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558723664997312469583047457404791967114286611756206332675762879381862765639290949992448⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_misc : w150D6Packet0021Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_vertices01 : sliceAll w150D6Packet0021Packet.geometry.vertices (fastVertexTest w150D6Packet0021Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_vertices02 : sliceAll w150D6Packet0021Packet.geometry.vertices (fastVertexTest w150D6Packet0021Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_vertices03 : sliceAll w150D6Packet0021Packet.geometry.vertices (fastVertexTest w150D6Packet0021Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_vertices04 : sliceAll w150D6Packet0021Packet.geometry.vertices (fastVertexTest w150D6Packet0021Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_vertices_all : sliceLedger w150D6Packet0021Packet.geometry.vertices (fastVertexTest w150D6Packet0021Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0021_vertices01, w150D6Packet0021_vertices02, w150D6Packet0021_vertices03, w150D6Packet0021_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_vertices_all_standard : sliceLedger w150D6Packet0021Packet.geometry.vertices (w150D6Packet0021Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0021_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_planes01 : sliceAll w150D6Packet0021Packet.geometry.planes (fun G => G.check w150D6Packet0021Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_planes02 : sliceAll w150D6Packet0021Packet.geometry.planes (fun G => G.check w150D6Packet0021Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_planes03 : sliceAll w150D6Packet0021Packet.geometry.planes (fun G => G.check w150D6Packet0021Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_planes04 : sliceAll w150D6Packet0021Packet.geometry.planes (fun G => G.check w150D6Packet0021Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_planes05 : sliceAll w150D6Packet0021Packet.geometry.planes (fun G => G.check w150D6Packet0021Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_planes_all : sliceLedger w150D6Packet0021Packet.geometry.planes (fun G => G.check w150D6Packet0021Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0021_planes01, w150D6Packet0021_planes02, w150D6Packet0021_planes03, w150D6Packet0021_planes04, w150D6Packet0021_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_pairs01 : sliceAll (List.range w150D6Packet0021Packet.geometry.faces.length) w150D6Packet0021Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_pairs02 : sliceAll (List.range w150D6Packet0021Packet.geometry.faces.length) w150D6Packet0021Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_pairs03 : sliceAll (List.range w150D6Packet0021Packet.geometry.faces.length) w150D6Packet0021Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_pairs04 : sliceAll (List.range w150D6Packet0021Packet.geometry.faces.length) w150D6Packet0021Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_pairs05 : sliceAll (List.range w150D6Packet0021Packet.geometry.faces.length) w150D6Packet0021Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_pairs_all : sliceLedger (List.range w150D6Packet0021Packet.geometry.faces.length) w150D6Packet0021Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0021_pairs01, w150D6Packet0021_pairs02, w150D6Packet0021_pairs03, w150D6Packet0021_pairs04, w150D6Packet0021_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_volumes01 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_volumes02 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_volumes03 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_volumes04 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_volumes05 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_volumes06 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_volumes07 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_volumes_all : sliceLedger (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0021_volumes01, w150D6Packet0021_volumes02, w150D6Packet0021_volumes03, w150D6Packet0021_volumes04, w150D6Packet0021_volumes05, w150D6Packet0021_volumes06, w150D6Packet0021_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0021 : List (ChamberPacket 5) := [w150D6Packet0021Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_checked : w150D6Packet0021.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0021_misc w150D6Packet0021_vertices_all_standard w150D6Packet0021_planes_all w150D6Packet0021_pairs_all w150D6Packet0021_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0021_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0021) 32651735040000000000000 257401152000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0022Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7908, 8760, 10020, 10092, 10164, 10656], 16⟩, [⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![508, 608, 608, 608, 608, 660], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 6, 10, 11, 12], ![0, 9, 6, 11, 12, 8], ![0, 9, 6, 11, 7, 8], ![0, 9, 6, 7, 8, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 11, 12, 8, 5], ![0, 9, 11, 12, 13, 5], ![0, 9, 11, 7, 8, 5], ![0, 9, 11, 7, 4, 5], ![0, 9, 11, 4, 13, 5], ![0, 9, 11, 4, 14, 13], ![0, 15, 2, 3, 4, 5], ![0, 15, 9, 3, 4, 5], ![0, 15, 9, 4, 13, 5], ![0, 15, 9, 4, 14, 13]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 25632⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 39180⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 19⟩], ⟨0, 56688⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 28⟩], ⟨0, 56688⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 4⟩, ⟨0, 28⟩], ⟨0, 56688⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨13, 0⟩, ⟨0, 56⟩], ⟨0, 56688⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨0, 56⟩], ⟨0, 56688⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 41⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 56880⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 15564⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨5, 0⟩, ⟨10, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨18960, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 12⟩, ⟨0, 11⟩], ⟨0, 50748⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 50748⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨17604, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨1980, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [9, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [10, 11, 12, 12, 12, 12, 12, 12, 8, 8, 8, 8], [11, 12, 12, 12, 12, 12, 12, 8, 8, 8, 8], [12, 12, 12, 12, 12, 12, 8, 8, 8, 8], [13, 14, 14, 15, 15, 8, 8, 8, 8], [14, 14, 15, 15, 8, 8, 8, 8], [15, 16, 16, 8, 8, 8, 8], [16, 16, 8, 8, 8, 8], [17, 8, 8, 8, 8], [8, 8, 8, 8], [18, 18, 18], [19, 19], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558723664997312466132174283996955869923213029439206574747167802302614643877502852792320⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_misc : w150D6Packet0022Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_vertices01 : sliceAll w150D6Packet0022Packet.geometry.vertices (fastVertexTest w150D6Packet0022Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_vertices02 : sliceAll w150D6Packet0022Packet.geometry.vertices (fastVertexTest w150D6Packet0022Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_vertices03 : sliceAll w150D6Packet0022Packet.geometry.vertices (fastVertexTest w150D6Packet0022Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_vertices04 : sliceAll w150D6Packet0022Packet.geometry.vertices (fastVertexTest w150D6Packet0022Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_vertices_all : sliceLedger w150D6Packet0022Packet.geometry.vertices (fastVertexTest w150D6Packet0022Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0022_vertices01, w150D6Packet0022_vertices02, w150D6Packet0022_vertices03, w150D6Packet0022_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_vertices_all_standard : sliceLedger w150D6Packet0022Packet.geometry.vertices (w150D6Packet0022Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0022_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_planes01 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_planes02 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_planes03 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_planes04 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_planes05 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_planes06 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_planes07 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_planes_all : sliceLedger w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0022_planes01, w150D6Packet0022_planes02, w150D6Packet0022_planes03, w150D6Packet0022_planes04, w150D6Packet0022_planes05, w150D6Packet0022_planes06, w150D6Packet0022_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_pairs01 : sliceAll (List.range w150D6Packet0022Packet.geometry.faces.length) w150D6Packet0022Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_pairs02 : sliceAll (List.range w150D6Packet0022Packet.geometry.faces.length) w150D6Packet0022Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_pairs03 : sliceAll (List.range w150D6Packet0022Packet.geometry.faces.length) w150D6Packet0022Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_pairs04 : sliceAll (List.range w150D6Packet0022Packet.geometry.faces.length) w150D6Packet0022Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_pairs05 : sliceAll (List.range w150D6Packet0022Packet.geometry.faces.length) w150D6Packet0022Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_pairs_all : sliceLedger (List.range w150D6Packet0022Packet.geometry.faces.length) w150D6Packet0022Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0022_pairs01, w150D6Packet0022_pairs02, w150D6Packet0022_pairs03, w150D6Packet0022_pairs04, w150D6Packet0022_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_volumes01 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_volumes02 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_volumes03 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_volumes04 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_volumes05 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_volumes06 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_volumes07 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_volumes_all : sliceLedger (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0022_volumes01, w150D6Packet0022_volumes02, w150D6Packet0022_volumes03, w150D6Packet0022_volumes04, w150D6Packet0022_volumes05, w150D6Packet0022_volumes06, w150D6Packet0022_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0022 : List (ChamberPacket 5) := [w150D6Packet0022Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_checked : w150D6Packet0022.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0022_misc w150D6Packet0022_vertices_all_standard w150D6Packet0022_planes_all w150D6Packet0022_pairs_all w150D6Packet0022_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0022_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0022) 32651735040000000000000 33890918400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0023Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9252, 9972, 10944, 11052, 11592, 11988], 18⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 8, 6, 7], ![0, 1, 2, 8, 9, 7], ![0, 1, 2, 10, 8, 9], ![0, 1, 8, 4, 11, 5], ![0, 1, 8, 4, 12, 11], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 11, 5], ![0, 1, 8, 9, 7, 5], ![0, 13, 1, 3, 4, 5], ![0, 13, 1, 4, 11, 5], ![0, 13, 1, 4, 12, 11], ![0, 13, 14, 1, 3, 4], ![0, 13, 14, 1, 4, 12], ![0, 13, 14, 15, 4, 12], ![0, 14, 1, 2, 3, 4], ![0, 14, 1, 2, 6, 4], ![0, 14, 1, 8, 4, 12], ![0, 14, 1, 8, 6, 4], ![0, 14, 1, 2, 10, 8], ![0, 14, 1, 2, 8, 6], ![0, 14, 16, 8, 4, 12], ![0, 14, 16, 8, 6, 4], ![0, 14, 16, 15, 4, 12], ![0, 14, 17, 2, 10, 8], ![0, 14, 17, 2, 8, 6], ![0, 14, 17, 16, 8, 6]], [
      ⟨⟨![⟨117, 0⟩, ⟨299, 0⟩, ⟨182, 0⟩, ⟨308, 0⟩, ⟨252, 0⟩], ⟨687996, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨40044, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [0, 1, 2, 12], [6, 7, 8, 9, 10, 11, 13, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 9⟩], ⟨0, 29952⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨299, 0⟩, ⟨308, 0⟩, ⟨182, 0⟩, ⟨252, 0⟩], ⟨687996, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨39, 0⟩, ⟨17, 0⟩, ⟨28, 0⟩], ⟨80088, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩], ⟨56688, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 234⟩, ⟨0, 286⟩, ⟨0, 403⟩, ⟨0, 169⟩, ⟨0, 207⟩], ⟨0, 760932⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨234, 0⟩, ⟨130, 0⟩, ⟨247, 0⟩, ⟨121, 0⟩, ⟨99, 0⟩], ⟨480132, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨22, 0⟩, ⟨31, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩], ⟨59904, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 33480⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨15564, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨18720, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [13, 15], [14, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨3096, 0⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨52, 0⟩, ⟨19, 0⟩], ⟨56688, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 41⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 56880⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨24, 0⟩, ⟨19, 0⟩], ⟨56688, 0⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 13⟩, ⟨0, 41⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 54648⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨24, 0⟩, ⟨19, 0⟩], ⟨58920, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨10, 0⟩], ⟨50748, 0⟩⟩, [20, 24], [21, 25]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [20, 21, 24, 25, 26], [22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 19⟩], ⟨0, 56688⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 12⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 10⟩], ⟨0, 49632⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨6, 0⟩], ⟨6192, 0⟩⟩, [27, 28], [29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [11, 12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [13, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [18, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22], [19, 19, 20, 20, 21, 21, 21, 22, 22, 22], [23, 24, 24, 21, 21, 21, 22, 22, 22], [24, 24, 21, 21, 21, 22, 22, 22], [25, 21, 21, 21, 22, 22, 22], [21, 21, 21, 22, 22, 22], [23, 26, 24, 24, 24], [26, 24, 24, 24], [24, 24, 24], [27, 28], [28], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558723664997312466132174284009510073393986390966878153593583135134819345759231667077120⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_misc : w150D6Packet0023Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_vertices01 : sliceAll w150D6Packet0023Packet.geometry.vertices (fastVertexTest w150D6Packet0023Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_vertices02 : sliceAll w150D6Packet0023Packet.geometry.vertices (fastVertexTest w150D6Packet0023Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_vertices03 : sliceAll w150D6Packet0023Packet.geometry.vertices (fastVertexTest w150D6Packet0023Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_vertices04 : sliceAll w150D6Packet0023Packet.geometry.vertices (fastVertexTest w150D6Packet0023Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_vertices05 : sliceAll w150D6Packet0023Packet.geometry.vertices (fastVertexTest w150D6Packet0023Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_vertices_all : sliceLedger w150D6Packet0023Packet.geometry.vertices (fastVertexTest w150D6Packet0023Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0023_vertices01, w150D6Packet0023_vertices02, w150D6Packet0023_vertices03, w150D6Packet0023_vertices04, w150D6Packet0023_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_vertices_all_standard : sliceLedger w150D6Packet0023Packet.geometry.vertices (w150D6Packet0023Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0023_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_planes01 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_planes02 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_planes03 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_planes04 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_planes05 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_planes06 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_planes07 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_planes08 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_planes09 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_planes10 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 27 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_planes_all : sliceLedger w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0023_planes01, w150D6Packet0023_planes02, w150D6Packet0023_planes03, w150D6Packet0023_planes04, w150D6Packet0023_planes05, w150D6Packet0023_planes06, w150D6Packet0023_planes07, w150D6Packet0023_planes08, w150D6Packet0023_planes09, w150D6Packet0023_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_pairs01 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_pairs02 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_pairs03 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_pairs04 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_pairs05 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_pairs06 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_pairs07 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_pairs08 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_pairs_all : sliceLedger (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0023_pairs01, w150D6Packet0023_pairs02, w150D6Packet0023_pairs03, w150D6Packet0023_pairs04, w150D6Packet0023_pairs05, w150D6Packet0023_pairs06, w150D6Packet0023_pairs07, w150D6Packet0023_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_volumes01 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_volumes02 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_volumes03 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_volumes04 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_volumes05 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_volumes06 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_volumes07 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_volumes08 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_volumes09 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_volumes10 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_volumes_all : sliceLedger (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0023_volumes01, w150D6Packet0023_volumes02, w150D6Packet0023_volumes03, w150D6Packet0023_volumes04, w150D6Packet0023_volumes05, w150D6Packet0023_volumes06, w150D6Packet0023_volumes07, w150D6Packet0023_volumes08, w150D6Packet0023_volumes09, w150D6Packet0023_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0023 : List (ChamberPacket 5) := [w150D6Packet0023Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_checked : w150D6Packet0023.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0023_misc w150D6Packet0023_vertices_all_standard w150D6Packet0023_planes_all w150D6Packet0023_pairs_all w150D6Packet0023_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0023_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0023) 32651735040000000000000 182424960000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0024Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10482, 10926, 12006, 12393, 12849, 13344], 20⟩, [⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 8, 6, 4], ![0, 1, 2, 8, 4, 9], ![0, 1, 2, 10, 8, 9], ![0, 1, 2, 10, 11, 9], ![0, 1, 2, 4, 11, 9], ![0, 1, 2, 4, 7, 11], ![0, 1, 4, 11, 9, 12], ![0, 1, 4, 5, 11, 12], ![0, 1, 4, 5, 7, 11], ![0, 13, 4, 11, 9, 12], ![0, 13, 4, 5, 11, 12], ![0, 13, 4, 5, 7, 11], ![0, 13, 14, 11, 9, 12], ![0, 13, 14, 15, 16, 12], ![0, 13, 14, 15, 9, 12], ![0, 13, 15, 16, 5, 12], ![0, 13, 15, 4, 5, 12], ![0, 13, 15, 4, 9, 12], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 4], ![0, 17, 2, 4, 5, 7], ![0, 17, 13, 4, 5, 7], ![0, 17, 2, 8, 6, 4], ![0, 17, 2, 8, 4, 9], ![0, 17, 2, 10, 8, 9], ![0, 17, 2, 10, 11, 9], ![0, 17, 2, 4, 11, 9], ![0, 17, 2, 4, 7, 11], ![0, 17, 18, 8, 6, 4], ![0, 17, 18, 8, 4, 9], ![0, 17, 18, 15, 4, 9], ![0, 17, 19, 10, 8, 9], ![0, 17, 19, 10, 11, 9], ![0, 17, 19, 18, 8, 9], ![0, 17, 19, 18, 15, 9], ![0, 17, 19, 14, 11, 9], ![0, 17, 19, 14, 15, 9], ![0, 17, 13, 4, 11, 9], ![0, 17, 13, 4, 7, 11], ![0, 17, 13, 15, 4, 9], ![0, 17, 13, 14, 11, 9], ![0, 17, 13, 14, 15, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 7⟩], ⟨0, 19800⟩⟩, [0, 21], [1, 22]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 19⟩], ⟨0, 56688⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 14⟩, ⟨0, 13⟩], ⟨0, 38244⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [21, 22, 23, 24]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 22284⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 16⟩], ⟨0, 40044⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 195⟩, ⟨0, 26⟩, ⟨0, 195⟩, ⟨0, 0⟩, ⟨0, 97⟩], ⟨0, 296460⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 18540⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨11, 0⟩], ⟨23400, 0⟩⟩, [5, 27, 34], [6, 28, 35]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨28, 0⟩, ⟨27, 0⟩], ⟨63444, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨143, 0⟩, ⟨286, 0⟩, ⟨143, 0⟩, ⟨364, 0⟩, ⟨241, 0⟩], ⟨697884, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨32208, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨10, 0⟩], ⟨50748, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨43872, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 43872⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2256⟩⟩, [12, 13, 14], [18, 19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [21, 22, 23, 24]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨15624, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨16, 0⟩, ⟨32, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨59496, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨7776, 0⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨34848, 0⟩⟩, [15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 7776⟩⟩, [16, 19], [17, 20]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨12, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨13536, 0⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 11⟩, ⟨0, 19⟩], ⟨0, 54408⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 5⟩, ⟨0, 13⟩], ⟨0, 43608⟩⟩, [21, 22, 23], [24]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 37104⟩⟩, [21, 22, 23, 24], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 336⟩, ⟨0, 193⟩, ⟨0, 364⟩, ⟨0, 169⟩, ⟨0, 273⟩], ⟨0, 781512⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 168⟩, ⟨0, 181⟩, ⟨0, 182⟩, ⟨0, 169⟩, ⟨0, 221⟩], ⟨0, 542856⟩⟩, [25, 26], [27, 28]⟩,
      ⟨⟨![⟨0, 180⟩, ⟨0, 37⟩, ⟨0, 195⟩, ⟨0, 0⟩, ⟨0, 104⟩], ⟨0, 299160⟩⟩, [25, 26], [29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 13704⟩⟩, [25, 26, 27, 28, 29, 30, 40, 41], [31, 32, 33, 42]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 217⟩, ⟨0, 221⟩, ⟨0, 169⟩, ⟨0, 221⟩], ⟨0, 583968⟩⟩, [25, 26, 27, 28, 29, 30], [34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 174⟩, ⟨0, 109⟩, ⟨0, 273⟩, ⟨0, 0⟩, ⟨0, 104⟩], ⟨0, 381384⟩⟩, [25, 26, 27, 28, 29, 30], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨25, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨60504, 0⟩⟩, [27, 28, 34, 35, 36, 37, 38, 39], [29, 30, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨132, 0⟩, ⟨275, 0⟩, ⟨143, 0⟩, ⟨338, 0⟩, ⟨234, 0⟩], ⟨665544, 0⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 58008⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 34608⟩⟩, [31, 32], [33]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 40704⟩⟩, [31, 32, 33], [34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 20904⟩⟩, [31, 32, 33], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨27000, 0⟩⟩, [34, 35], [36, 37]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩], ⟨34200, 0⟩⟩, [34, 35], [38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨19800, 0⟩⟩, [36, 37], [38, 39]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨23400, 0⟩⟩, [38, 43], [39, 44]⟩,
      ⟨⟨![⟨153, 0⟩, ⟨192, 0⟩, ⟨208, 0⟩, ⟨169, 0⟩, ⟨169, 0⟩], ⟨523464, 0⟩⟩, [40], [41]⟩,
      ⟨⟨![⟨0, 153⟩, ⟨0, 192⟩, ⟨0, 208⟩, ⟨0, 143⟩, ⟨0, 195⟩], ⟨0, 523464⟩⟩, [40, 41], [43, 44]⟩,
      ⟨⟨![⟨0, 157⟩, ⟨0, 144⟩, ⟨0, 156⟩, ⟨0, 143⟩, ⟨0, 195⟩], ⟨0, 468648⟩⟩, [42], [43, 44]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 13, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [14, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [21, 21, 22, 22, 22, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [23, 22, 22, 22, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [22, 22, 22, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [24, 24, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [23, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [0, 25, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [25, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [28, 29, 29, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33], [29, 29, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33], [10, 34, 34, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33], [34, 34, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33], [35, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33], [31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33], [36, 37, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39], [37, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39], [38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39], [10, 40, 40, 41, 41, 34, 34, 34, 34, 34], [40, 40, 41, 41, 34, 34, 34, 34, 34], [42, 43, 43, 34, 34, 34, 34, 34], [43, 43, 34, 34, 34, 34, 34], [44, 34, 34, 34, 34, 34], [34, 34, 34, 34, 34], [45, 31, 46, 46], [31, 46, 46], [47, 47], [44], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558723664997312466132174284009510073396909394241539959429990466114625684130409941565440⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_misc : w150D6Packet0024Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_vertices01 : sliceAll w150D6Packet0024Packet.geometry.vertices (fastVertexTest w150D6Packet0024Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_vertices02 : sliceAll w150D6Packet0024Packet.geometry.vertices (fastVertexTest w150D6Packet0024Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_vertices03 : sliceAll w150D6Packet0024Packet.geometry.vertices (fastVertexTest w150D6Packet0024Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_vertices04 : sliceAll w150D6Packet0024Packet.geometry.vertices (fastVertexTest w150D6Packet0024Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_vertices05 : sliceAll w150D6Packet0024Packet.geometry.vertices (fastVertexTest w150D6Packet0024Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_vertices_all : sliceLedger w150D6Packet0024Packet.geometry.vertices (fastVertexTest w150D6Packet0024Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0024_vertices01, w150D6Packet0024_vertices02, w150D6Packet0024_vertices03, w150D6Packet0024_vertices04, w150D6Packet0024_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_vertices_all_standard : sliceLedger w150D6Packet0024Packet.geometry.vertices (w150D6Packet0024Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0024_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes01 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes02 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes03 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes04 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes05 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes06 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes07 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes08 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes09 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes10 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes11 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes12 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes13 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes14 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes15 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes16 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_planes_all : sliceLedger w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0024_planes01, w150D6Packet0024_planes02, w150D6Packet0024_planes03, w150D6Packet0024_planes04, w150D6Packet0024_planes05, w150D6Packet0024_planes06, w150D6Packet0024_planes07, w150D6Packet0024_planes08, w150D6Packet0024_planes09, w150D6Packet0024_planes10, w150D6Packet0024_planes11, w150D6Packet0024_planes12, w150D6Packet0024_planes13, w150D6Packet0024_planes14, w150D6Packet0024_planes15, w150D6Packet0024_planes16] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs01 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs02 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs03 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs04 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs05 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs06 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs07 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs08 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs09 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs10 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs11 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs12 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 44 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_pairs_all : sliceLedger (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0024_pairs01, w150D6Packet0024_pairs02, w150D6Packet0024_pairs03, w150D6Packet0024_pairs04, w150D6Packet0024_pairs05, w150D6Packet0024_pairs06, w150D6Packet0024_pairs07, w150D6Packet0024_pairs08, w150D6Packet0024_pairs09, w150D6Packet0024_pairs10, w150D6Packet0024_pairs11, w150D6Packet0024_pairs12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes01 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes02 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes03 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes04 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes05 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes06 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes07 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes08 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes09 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes10 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes11 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes12 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes13 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes14 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes15 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volumes_all : sliceLedger (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0024_volumes01, w150D6Packet0024_volumes02, w150D6Packet0024_volumes03, w150D6Packet0024_volumes04, w150D6Packet0024_volumes05, w150D6Packet0024_volumes06, w150D6Packet0024_volumes07, w150D6Packet0024_volumes08, w150D6Packet0024_volumes09, w150D6Packet0024_volumes10, w150D6Packet0024_volumes11, w150D6Packet0024_volumes12, w150D6Packet0024_volumes13, w150D6Packet0024_volumes14, w150D6Packet0024_volumes15] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0024 : List (ChamberPacket 5) := [w150D6Packet0024Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_checked : w150D6Packet0024.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0024_misc w150D6Packet0024_vertices_all_standard w150D6Packet0024_planes_all w150D6Packet0024_pairs_all w150D6Packet0024_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0024_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0024) 32651735040000000000000 375898060800 = true := by decide +kernel

end Goldbach.DS7.Finite

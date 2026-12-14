import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data021
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data022

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data049 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0044Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11608, 11952, 13328, 13490, 13986, 14836], 22⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![472, 472, 660, 660, 660, 676], 1⟩, ⟨![1674, 1674, 1808, 1808, 1808, 2028], 3⟩, ⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![558, 558, 604, 604, 604, 672], 1⟩, ⟨![558, 558, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 5, 10], ![0, 1, 8, 9, 4, 5], ![0, 1, 11, 7, 5, 10], ![0, 1, 11, 7, 12, 10], ![0, 1, 11, 6, 7, 5], ![0, 1, 11, 6, 4, 5], ![0, 1, 11, 9, 5, 10], ![0, 1, 11, 9, 4, 5], ![0, 13, 8, 3, 4, 5], ![0, 13, 8, 9, 5, 10], ![0, 13, 8, 9, 4, 5], ![0, 13, 14, 9, 5, 10], ![0, 13, 14, 9, 4, 5], ![0, 13, 14, 15, 5, 10], ![0, 16, 11, 7, 5, 10], ![0, 16, 11, 7, 12, 10], ![0, 16, 11, 6, 7, 5], ![0, 16, 11, 6, 4, 5], ![0, 16, 11, 9, 5, 10], ![0, 16, 11, 9, 4, 5], ![0, 16, 17, 7, 5, 10], ![0, 16, 17, 7, 12, 10], ![0, 16, 17, 15, 5, 10], ![0, 16, 14, 9, 5, 10], ![0, 16, 14, 9, 4, 5], ![0, 16, 14, 15, 5, 10]], [
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨111552, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 49284⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 27⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 49284⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 37⟩, ⟨0, 41⟩], ⟨0, 114192⟩⟩, [1, 8, 20], [2, 9, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 36300⟩⟩, [3, 12], [4, 5, 13, 14]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩], ⟨123924, 0⟩⟩, [3, 4, 5, 12, 13, 14, 15, 16, 17], [6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨47, 0⟩, ⟨0, 8⟩], ⟨0, 0⟩⟩, [4, 10, 13, 15, 22, 27], [5, 11, 14, 16, 23, 28]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨56, 0⟩, ⟨28, 0⟩, ⟨45, 0⟩], ⟨125904, 0⟩⟩, [6, 18], [7, 19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨11, 0⟩], ⟨38064, 0⟩⟩, [6, 7, 18, 19], [8, 9, 20, 21]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 45⟩], ⟨0, 125904⟩⟩, [6, 7, 18, 19, 24, 25, 26], [10, 11, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 57⟩, ⟨0, 57⟩], ⟨0, 161040⟩⟩, [8, 9, 20, 21], [10, 11, 22, 23]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 43⟩, ⟨39, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 36300⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 43⟩, ⟨39, 0⟩, ⟨0, 47⟩, ⟨8, 0⟩], ⟨0, 0⟩⟩, [15, 16, 27, 28], [17, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 27⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 11⟩], ⟨0, 38064⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 58⟩, ⟨0, 51⟩, ⟨0, 57⟩, ⟨0, 57⟩], ⟨0, 161040⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 4⟩], ⟨0, 11712⟩⟩, [24, 25], [26]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 13, 13, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 13, 13, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 13, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 10, 10, 11, 11, 15, 15, 15, 16, 16, 16], [10, 10, 11, 11, 15, 15, 15, 16, 16, 16], [5, 12, 12, 15, 15, 15, 16, 16, 16], [12, 12, 15, 15, 15, 16, 16, 16], [8, 15, 15, 15, 16, 16, 16], [15, 15, 15, 16, 16, 16], [17, 18, 11, 11, 11], [18, 11, 11, 11], [11, 11, 11], [8, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722716428517434037901374116000882225568304855315975561200836749077577799781536759808⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_misc : w150D6Packet0044Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_vertices01 : sliceAll w150D6Packet0044Packet.geometry.vertices (fastVertexTest w150D6Packet0044Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_vertices02 : sliceAll w150D6Packet0044Packet.geometry.vertices (fastVertexTest w150D6Packet0044Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_vertices03 : sliceAll w150D6Packet0044Packet.geometry.vertices (fastVertexTest w150D6Packet0044Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_vertices04 : sliceAll w150D6Packet0044Packet.geometry.vertices (fastVertexTest w150D6Packet0044Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_vertices05 : sliceAll w150D6Packet0044Packet.geometry.vertices (fastVertexTest w150D6Packet0044Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_vertices_all : sliceLedger w150D6Packet0044Packet.geometry.vertices (fastVertexTest w150D6Packet0044Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0044_vertices01, w150D6Packet0044_vertices02, w150D6Packet0044_vertices03, w150D6Packet0044_vertices04, w150D6Packet0044_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_vertices_all_standard : sliceLedger w150D6Packet0044Packet.geometry.vertices (w150D6Packet0044Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0044_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_planes01 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_planes02 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_planes03 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_planes04 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_planes05 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_planes06 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_planes07 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 18 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_planes_all : sliceLedger w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0044_planes01, w150D6Packet0044_planes02, w150D6Packet0044_planes03, w150D6Packet0044_planes04, w150D6Packet0044_planes05, w150D6Packet0044_planes06, w150D6Packet0044_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_pairs01 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_pairs02 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_pairs03 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_pairs04 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_pairs05 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_pairs06 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_pairs07 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_pairs08 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_pairs_all : sliceLedger (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0044_pairs01, w150D6Packet0044_pairs02, w150D6Packet0044_pairs03, w150D6Packet0044_pairs04, w150D6Packet0044_pairs05, w150D6Packet0044_pairs06, w150D6Packet0044_pairs07, w150D6Packet0044_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_volumes01 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_volumes02 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_volumes03 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_volumes04 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_volumes05 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_volumes06 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_volumes07 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_volumes08 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_volumes09 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_volumes10 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_volumes_all : sliceLedger (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0044_volumes01, w150D6Packet0044_volumes02, w150D6Packet0044_volumes03, w150D6Packet0044_volumes04, w150D6Packet0044_volumes05, w150D6Packet0044_volumes06, w150D6Packet0044_volumes07, w150D6Packet0044_volumes08, w150D6Packet0044_volumes09, w150D6Packet0044_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0044 : List (ChamberPacket 5) := [w150D6Packet0044Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_checked : w150D6Packet0044.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0044_misc w150D6Packet0044_vertices_all_standard w150D6Packet0044_planes_all w150D6Packet0044_pairs_all w150D6Packet0044_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0044_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0044) 32651735040000000000000 122136272000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0045 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8300, 9576, 9612, 9648, 9668, 10796], 16⟩, [⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722716428516550614368984911281887103121523992234280077718753256607390250044196126720⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0045_fast : w150D6Packet0045.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0045_checked : w150D6Packet0045.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0045_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0045_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0045) 32651735040000000000000 32409600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0046Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10636, 11724, 11780, 11836, 12536, 13488], 20⟩, [⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 11, 12, 4], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 6, 3, 4], ![0, 13, 1, 6, 7, 4], ![0, 13, 14, 6, 3, 4], ![0, 13, 14, 6, 7, 4], ![0, 13, 14, 11, 3, 4], ![0, 13, 14, 11, 12, 4], ![0, 13, 14, 15, 7, 4], ![0, 13, 14, 15, 12, 4], ![0, 13, 10, 2, 3, 4], ![0, 13, 10, 11, 3, 4], ![0, 13, 10, 11, 12, 4]], [
      ⟨⟨![⟨12, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨18, 0⟩], ⟨47736, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 18⟩], ⟨0, 54432⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 6⟩], ⟨0, 12600⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩, ⟨18, 0⟩], ⟨47736, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩], ⟨47736, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨54180, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨3960, 0⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨3960, 0⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 29⟩, ⟨0, 14⟩, ⟨0, 2⟩, ⟨0, 12⟩], ⟨0, 41940⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 47⟩, ⟨0, 42⟩], ⟨0, 129780⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [9, 11, 13, 14], [10, 12, 15, 16]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 42⟩, ⟨0, 44⟩, ⟨0, 40⟩], ⟨0, 123924⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 28⟩, ⟨0, 2⟩, ⟨0, 12⟩], ⟨0, 41940⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 38⟩], ⟨0, 118068⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 10, 10, 10, 10, 10, 10, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 13, 13, 14, 14, 15, 15, 15], [13, 13, 14, 14, 15, 15, 15], [8, 12, 12, 15, 15, 15], [12, 12, 15, 15, 15], [16, 15, 15, 15], [15, 15, 15], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722716428516550614368984923836090573894885519905858924134086088812092131773010411520⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_misc : w150D6Packet0046Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_vertices01 : sliceAll w150D6Packet0046Packet.geometry.vertices (fastVertexTest w150D6Packet0046Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_vertices02 : sliceAll w150D6Packet0046Packet.geometry.vertices (fastVertexTest w150D6Packet0046Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_vertices03 : sliceAll w150D6Packet0046Packet.geometry.vertices (fastVertexTest w150D6Packet0046Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_vertices04 : sliceAll w150D6Packet0046Packet.geometry.vertices (fastVertexTest w150D6Packet0046Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_vertices_all : sliceLedger w150D6Packet0046Packet.geometry.vertices (fastVertexTest w150D6Packet0046Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0046_vertices01, w150D6Packet0046_vertices02, w150D6Packet0046_vertices03, w150D6Packet0046_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_vertices_all_standard : sliceLedger w150D6Packet0046Packet.geometry.vertices (w150D6Packet0046Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0046_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_planes01 : sliceAll w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_planes02 : sliceAll w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_planes03 : sliceAll w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_planes04 : sliceAll w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_planes05 : sliceAll w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_planes06 : sliceAll w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 15 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_planes_all : sliceLedger w150D6Packet0046Packet.geometry.planes (fun G => G.check w150D6Packet0046Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0046_planes01, w150D6Packet0046_planes02, w150D6Packet0046_planes03, w150D6Packet0046_planes04, w150D6Packet0046_planes05, w150D6Packet0046_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_pairs01 : sliceAll (List.range w150D6Packet0046Packet.geometry.faces.length) w150D6Packet0046Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_pairs02 : sliceAll (List.range w150D6Packet0046Packet.geometry.faces.length) w150D6Packet0046Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_pairs03 : sliceAll (List.range w150D6Packet0046Packet.geometry.faces.length) w150D6Packet0046Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_pairs04 : sliceAll (List.range w150D6Packet0046Packet.geometry.faces.length) w150D6Packet0046Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_pairs05 : sliceAll (List.range w150D6Packet0046Packet.geometry.faces.length) w150D6Packet0046Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_pairs_all : sliceLedger (List.range w150D6Packet0046Packet.geometry.faces.length) w150D6Packet0046Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0046_pairs01, w150D6Packet0046_pairs02, w150D6Packet0046_pairs03, w150D6Packet0046_pairs04, w150D6Packet0046_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_volumes01 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_volumes02 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_volumes03 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_volumes04 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_volumes05 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_volumes06 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_volumes07 : sliceAll (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_volumes_all : sliceLedger (List.finRange w150D6Packet0046Packet.masses.length) (w150D6Packet0046Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0046_volumes01, w150D6Packet0046_volumes02, w150D6Packet0046_volumes03, w150D6Packet0046_volumes04, w150D6Packet0046_volumes05, w150D6Packet0046_volumes06, w150D6Packet0046_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0046 : List (ChamberPacket 5) := [w150D6Packet0046Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_checked : w150D6Packet0046.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0046_misc w150D6Packet0046_vertices_all_standard w150D6Packet0046_planes_all w150D6Packet0046_pairs_all w150D6Packet0046_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0046_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0046) 32651735040000000000000 1025971200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0047Packet : ChamberPacket 5 :=
  ⟨⟨⟨![15218, 16110, 16206, 16704, 17682, 18880], 28⟩, [⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 11, 6, 4, 5], ![0, 1, 11, 6, 7, 5], ![0, 1, 11, 9, 4, 5], ![0, 1, 11, 9, 10, 5], ![0, 1, 11, 12, 7, 5], ![0, 1, 11, 12, 10, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 15, 4, 5], ![0, 13, 14, 15, 16, 5], ![0, 13, 17, 6, 4, 5], ![0, 13, 17, 6, 7, 5], ![0, 13, 17, 18, 7, 5], ![0, 13, 17, 18, 16, 5], ![0, 13, 17, 15, 4, 5], ![0, 13, 17, 15, 16, 5], ![0, 19, 8, 3, 4, 5], ![0, 19, 8, 9, 4, 5], ![0, 19, 8, 9, 10, 5], ![0, 19, 14, 3, 4, 5], ![0, 19, 14, 15, 4, 5], ![0, 19, 14, 15, 16, 5], ![0, 19, 20, 9, 4, 5], ![0, 19, 20, 9, 10, 5], ![0, 19, 20, 21, 10, 5], ![0, 19, 20, 21, 16, 5], ![0, 19, 20, 15, 4, 5], ![0, 19, 20, 15, 16, 5], ![0, 22, 11, 6, 4, 5], ![0, 22, 11, 6, 7, 5], ![0, 22, 11, 9, 4, 5], ![0, 22, 11, 9, 10, 5], ![0, 22, 11, 12, 7, 5], ![0, 22, 11, 12, 10, 5], ![0, 22, 23, 12, 7, 5], ![0, 22, 23, 12, 10, 5], ![0, 22, 23, 18, 7, 5], ![0, 22, 23, 18, 16, 5], ![0, 22, 23, 21, 10, 5], ![0, 22, 23, 21, 16, 5], ![0, 22, 17, 6, 4, 5], ![0, 22, 17, 6, 7, 5], ![0, 22, 17, 18, 7, 5], ![0, 22, 17, 18, 16, 5], ![0, 22, 17, 15, 4, 5], ![0, 22, 17, 15, 16, 5], ![0, 22, 20, 9, 4, 5], ![0, 22, 20, 9, 10, 5], ![0, 22, 20, 21, 10, 5], ![0, 22, 20, 21, 16, 5], ![0, 22, 20, 15, 4, 5], ![0, 22, 20, 15, 16, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨7656, 0⟩⟩, [0, 3, 4, 5, 12, 15, 16, 17, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [1, 2, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 20, 21, 22, 23, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 45⟩, ⟨0, 49⟩], ⟨0, 135360⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 20520⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 6660⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 29⟩, ⟨0, 29⟩, ⟨0, 27⟩, ⟨0, 29⟩], ⟨0, 82548⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 13644⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨7656, 0⟩⟩, [1, 6, 8, 9, 13, 18, 36, 38, 39, 48], [2, 7, 10, 11, 14, 19, 37, 40, 41, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨43, 0⟩, ⟨45, 0⟩, ⟨37, 0⟩], ⟨73800, 0⟩⟩, [3, 24], [4, 5, 25, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨37, 0⟩], ⟨73800, 0⟩⟩, [4, 8, 25, 30, 38, 54], [5, 9, 26, 31, 39, 55]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 44⟩, ⟨0, 43⟩, ⟨0, 42⟩, ⟨0, 46⟩], ⟨0, 127704⟩⟩, [6, 7, 36, 37], [8, 9, 38, 39]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 20520⟩⟩, [6, 7, 36, 37], [10, 11, 40, 41]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 39⟩, ⟨0, 43⟩], ⟨0, 120048⟩⟩, [10, 40, 42], [11, 41, 43]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9912⟩⟩, [12, 13, 14, 18, 19, 20, 44, 48, 49, 50], [15, 16, 17, 21, 22, 23, 45, 51, 52, 53]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2256⟩⟩, [12, 13, 14], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 23⟩], ⟨0, 62724⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 9132⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [15, 27], [16, 17, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [16, 22, 28, 34, 52, 58], [17, 23, 29, 35, 53, 59]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2256⟩⟩, [18, 19, 48, 49], [20, 21, 50, 51]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [20, 21, 42, 43, 44, 45, 46, 47, 50, 51], [22, 23, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨45, 0⟩, ⟨61, 0⟩], ⟨95400, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 2⟩, ⟨55, 0⟩, ⟨63, 0⟩, ⟨55, 0⟩], ⟨106200, 0⟩⟩, [24, 25, 26], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨31, 0⟩], ⟨63000, 0⟩⟩, [27, 28, 29], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨63, 0⟩, ⟨55, 0⟩], ⟨106200, 0⟩⟩, [30, 31, 54, 55], [32, 33, 56, 57]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨55, 0⟩], ⟨84600, 0⟩⟩, [30, 31, 54, 55], [34, 35, 58, 59]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨33, 0⟩, ⟨49, 0⟩], ⟨73800, 0⟩⟩, [32, 46, 56], [33, 47, 57]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 31⟩], ⟨0, 63000⟩⟩, [32, 33, 56, 57], [34, 35, 58, 59]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 5⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 27288⟩⟩, [36, 37, 38, 39, 40, 41], [42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨0, 11064⟩⟩, [36, 37, 38, 39, 40, 41], [48, 49, 50, 51, 52, 53]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 56⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 157440⟩⟩, [36, 37, 38, 39, 40, 41], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨0, 8808⟩⟩, [42, 43], [44, 45]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 53⟩, ⟨0, 53⟩, ⟨0, 48⟩, ⟨0, 52⟩], ⟨0, 149784⟩⟩, [42, 43], [46, 47]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨18264, 0⟩⟩, [42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 36⟩, ⟨0, 40⟩], ⟨0, 110136⟩⟩, [44, 45], [46, 47]⟩,
      ⟨⟨![⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 43⟩], ⟨0, 117792⟩⟩, [48, 49, 50, 51, 52, 53], [54, 55, 56, 57, 58, 59]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 9, 9, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [6, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 16, 0, 0, 0, 0, 0, 0, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 0, 0, 0, 0, 0, 0, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [0, 0, 0, 0, 0, 0, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [6, 18, 18, 12, 12, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [18, 18, 12, 12, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [12, 19, 19, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [19, 19, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [7, 7, 20, 20, 20, 21, 21, 21, 21, 21, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 20, 20, 20, 21, 21, 21, 21, 21, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [20, 20, 20, 21, 21, 21, 21, 21, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [16, 16, 22, 22, 22, 22, 22, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [17, 22, 22, 22, 22, 22, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [22, 22, 22, 22, 22, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 23, 23, 24, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [23, 23, 24, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [25, 26, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [26, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [6, 9, 9, 10, 10, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29], [9, 9, 10, 10, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29], [8, 6, 6, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29], [6, 6, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29], [11, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29], [27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29], [11, 30, 30, 31, 31, 32, 32, 32, 32, 32, 32, 19, 19, 19, 19, 19, 19], [30, 30, 31, 31, 32, 32, 32, 32, 32, 32, 19, 19, 19, 19, 19, 19], [12, 33, 33, 32, 32, 32, 32, 32, 32, 19, 19, 19, 19, 19, 19], [33, 33, 32, 32, 32, 32, 32, 32, 19, 19, 19, 19, 19, 19], [25, 32, 32, 32, 32, 32, 32, 19, 19, 19, 19, 19, 19], [32, 32, 32, 32, 32, 32, 19, 19, 19, 19, 19, 19], [6, 18, 18, 12, 12, 34, 34, 34, 34, 34, 34], [18, 18, 12, 12, 34, 34, 34, 34, 34, 34], [12, 19, 19, 34, 34, 34, 34, 34, 34], [19, 19, 34, 34, 34, 34, 34, 34], [17, 34, 34, 34, 34, 34, 34], [34, 34, 34, 34, 34, 34], [8, 23, 23, 24, 24], [23, 23, 24, 24], [25, 26, 26], [26, 26], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0063 w150MassD6Chunk0063_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨27, by decide⟩],
    161390602950985728260060282036213558722716428516550614368984923836090576817888794567664760541417068618430502951284899840⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0048Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8928, 8968, 9008, 9654, 10258, 10784], 16⟩, [⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![558, 558, 558, 625, 625, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 13, 8, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 14, 3, 4, 5], ![0, 9, 14, 11, 4, 5], ![0, 9, 14, 11, 12, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 14, 11, 4, 5], ![0, 15, 14, 11, 12, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 22440⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 37⟩], ⟨0, 99132⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [2, 5, 7, 9, 10], [3, 6, 8, 11, 12]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 38064⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 39⟩, ⟨0, 43⟩], ⟨0, 120048⟩⟩, [4, 5, 6], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 40⟩, ⟨0, 39⟩, ⟨0, 37⟩, ⟨0, 41⟩], ⟨0, 114192⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 38064⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [9, 14, 18], [10, 15, 19]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 35⟩, ⟨0, 39⟩], ⟨0, 108336⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 2⟩, ⟨39, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [13, 17], [14, 15, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨45756, 0⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [4, 8, 8, 9, 9, 10, 10, 10, 7, 7, 7, 7], [8, 8, 9, 9, 10, 10, 10, 7, 7, 7, 7], [11, 4, 4, 10, 10, 10, 7, 7, 7, 7], [4, 4, 10, 10, 10, 7, 7, 7, 7], [12, 10, 10, 10, 7, 7, 7, 7], [10, 10, 10, 7, 7, 7, 7], [13, 13, 7, 7, 7, 7], [11, 7, 7, 7, 7], [7, 7, 7, 7], [14, 14, 14], [13, 13], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨47, by decide⟩],
    161390602950985728260060282036213558722716428516550614368984923836090576817175170721311780759344250662234430570181427200⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_misc : w150D6Packet0048Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_vertices01 : sliceAll w150D6Packet0048Packet.geometry.vertices (fastVertexTest w150D6Packet0048Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_vertices02 : sliceAll w150D6Packet0048Packet.geometry.vertices (fastVertexTest w150D6Packet0048Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_vertices03 : sliceAll w150D6Packet0048Packet.geometry.vertices (fastVertexTest w150D6Packet0048Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_vertices04 : sliceAll w150D6Packet0048Packet.geometry.vertices (fastVertexTest w150D6Packet0048Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_vertices_all : sliceLedger w150D6Packet0048Packet.geometry.vertices (fastVertexTest w150D6Packet0048Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0048_vertices01, w150D6Packet0048_vertices02, w150D6Packet0048_vertices03, w150D6Packet0048_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_vertices_all_standard : sliceLedger w150D6Packet0048Packet.geometry.vertices (w150D6Packet0048Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0048_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_planes01 : sliceAll w150D6Packet0048Packet.geometry.planes (fun G => G.check w150D6Packet0048Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_planes02 : sliceAll w150D6Packet0048Packet.geometry.planes (fun G => G.check w150D6Packet0048Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_planes03 : sliceAll w150D6Packet0048Packet.geometry.planes (fun G => G.check w150D6Packet0048Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_planes04 : sliceAll w150D6Packet0048Packet.geometry.planes (fun G => G.check w150D6Packet0048Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_planes05 : sliceAll w150D6Packet0048Packet.geometry.planes (fun G => G.check w150D6Packet0048Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_planes_all : sliceLedger w150D6Packet0048Packet.geometry.planes (fun G => G.check w150D6Packet0048Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0048_planes01, w150D6Packet0048_planes02, w150D6Packet0048_planes03, w150D6Packet0048_planes04, w150D6Packet0048_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_pairs01 : sliceAll (List.range w150D6Packet0048Packet.geometry.faces.length) w150D6Packet0048Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_pairs02 : sliceAll (List.range w150D6Packet0048Packet.geometry.faces.length) w150D6Packet0048Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_pairs03 : sliceAll (List.range w150D6Packet0048Packet.geometry.faces.length) w150D6Packet0048Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_pairs04 : sliceAll (List.range w150D6Packet0048Packet.geometry.faces.length) w150D6Packet0048Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_pairs05 : sliceAll (List.range w150D6Packet0048Packet.geometry.faces.length) w150D6Packet0048Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_pairs_all : sliceLedger (List.range w150D6Packet0048Packet.geometry.faces.length) w150D6Packet0048Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0048_pairs01, w150D6Packet0048_pairs02, w150D6Packet0048_pairs03, w150D6Packet0048_pairs04, w150D6Packet0048_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_volumes01 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_volumes02 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_volumes03 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_volumes04 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_volumes05 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_volumes06 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_volumes07 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_volumes_all : sliceLedger (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0048_volumes01, w150D6Packet0048_volumes02, w150D6Packet0048_volumes03, w150D6Packet0048_volumes04, w150D6Packet0048_volumes05, w150D6Packet0048_volumes06, w150D6Packet0048_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0048 : List (ChamberPacket 5) := [w150D6Packet0048Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_checked : w150D6Packet0048.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0048_misc w150D6Packet0048_vertices_all_standard w150D6Packet0048_planes_all w150D6Packet0048_pairs_all w150D6Packet0048_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0048_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0048) 32651735040000000000000 705772800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0049Packet : ChamberPacket 5 :=
  ⟨⟨⟨![15438, 15930, 16328, 16601, 17623, 18880], 28⟩, [⟨![558, 558, 604, 604, 604, 672], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![558, 558, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![1674, 1674, 1808, 1808, 1808, 2028], 3⟩, ⟨![562, 562, 600, 600, 600, 676], 1⟩, ⟨![564, 564, 600, 600, 600, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 3, 4, 5], ![0, 1, 10, 3, 6, 5], ![0, 1, 10, 11, 4, 5], ![0, 1, 10, 11, 12, 4], ![0, 1, 10, 13, 3, 4], ![0, 1, 10, 13, 12, 4], ![0, 1, 14, 7, 4, 5], ![0, 1, 14, 7, 8, 5], ![0, 1, 14, 11, 4, 5], ![0, 1, 14, 11, 12, 4], ![0, 1, 14, 15, 7, 4], ![0, 1, 14, 15, 12, 4], ![0, 1, 16, 2, 3, 4], ![0, 1, 16, 2, 7, 4], ![0, 1, 16, 13, 3, 4], ![0, 1, 16, 13, 12, 4], ![0, 1, 16, 15, 7, 4], ![0, 1, 16, 15, 12, 4], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 5], ![0, 17, 2, 7, 4, 5], ![0, 17, 2, 7, 8, 5], ![0, 17, 2, 9, 6, 5], ![0, 17, 2, 9, 8, 5], ![0, 17, 18, 3, 4, 5], ![0, 17, 18, 3, 6, 5], ![0, 17, 18, 19, 3, 6], ![0, 17, 20, 2, 3, 6], ![0, 17, 20, 2, 9, 6], ![0, 17, 20, 19, 3, 6], ![0, 21, 10, 3, 4, 5], ![0, 21, 10, 3, 6, 5], ![0, 21, 10, 11, 4, 5], ![0, 21, 10, 11, 12, 4], ![0, 21, 10, 13, 3, 4], ![0, 21, 10, 13, 12, 4], ![0, 21, 18, 3, 4, 5], ![0, 21, 18, 3, 6, 5], ![0, 21, 18, 19, 3, 6], ![0, 21, 22, 10, 3, 6], ![0, 21, 22, 10, 13, 3], ![0, 21, 22, 19, 3, 6], ![0, 23, 1, 2, 3, 6], ![0, 23, 1, 2, 9, 6], ![0, 23, 1, 10, 3, 6], ![0, 23, 1, 10, 13, 3], ![0, 23, 1, 16, 2, 3], ![0, 23, 1, 16, 13, 3], ![0, 23, 20, 2, 3, 6], ![0, 23, 20, 2, 9, 6], ![0, 23, 20, 19, 3, 6], ![0, 23, 22, 10, 3, 6], ![0, 23, 22, 10, 13, 3], ![0, 23, 22, 19, 3, 6]], [
      ⟨⟨![⟨0, 85⟩, ⟨0, 143⟩, ⟨0, 170⟩, ⟨0, 398⟩, ⟨0, 296⟩], ⟨0, 649080⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨40, 0⟩, ⟨51, 0⟩, ⟨57, 0⟩, ⟨57, 0⟩], ⟨140952, 0⟩⟩, [0, 1, 4, 6, 7, 8, 9, 10, 11, 18, 20, 21], [2, 3, 5, 12, 13, 14, 15, 16, 17, 19, 22, 23]⟩,
      ⟨⟨![⟨255, 0⟩, ⟨257, 0⟩, ⟨340, 0⟩, ⟨172, 0⟩, ⟨274, 0⟩], ⟨760440, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 255⟩, ⟨0, 257⟩, ⟨0, 255⟩, ⟨0, 257⟩, ⟨0, 274⟩], ⟨0, 760440⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 57⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨11, 0⟩], ⟨0, 55680⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨83, 0⟩, ⟨0, 0⟩, ⟨168, 0⟩, ⟨66, 0⟩], ⟨235080, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 11⟩], ⟨0, 39180⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 53308⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 41400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨57, 0⟩, ⟨85, 0⟩, ⟨0, 113⟩, ⟨0, 11⟩], ⟨55680, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 172⟩, ⟨0, 255⟩, ⟨0, 937⟩, ⟨0, 614⟩], ⟨0, 1186800⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨86, 0⟩, ⟨255, 0⟩, ⟨341, 0⟩, ⟨307, 0⟩], ⟨593400, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 255⟩, ⟨247, 0⟩, ⟨0, 76⟩], ⟨0, 55200⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨325, 0⟩, ⟨306, 0⟩, ⟨342, 0⟩, ⟨342, 0⟩], ⟨959544, 0⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨47, 0⟩, ⟨0, 8⟩], ⟨0, 0⟩⟩, [8, 14, 38], [9, 15, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨0, 357⟩, ⟨0, 399⟩, ⟨0, 399⟩], ⟨0, 759000⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨234, 0⟩, ⟨663, 0⟩, ⟨965, 0⟩, ⟨829, 0⟩], ⟨1614600, 0⟩⟩, [10, 20], [11, 21]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨56, 0⟩, ⟨28, 0⟩, ⟨45, 0⟩], ⟨125904, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 45⟩], ⟨0, 125904⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨11, 0⟩], ⟨38064, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨57, 0⟩, ⟨57, 0⟩], ⟨161040, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 37⟩, ⟨0, 41⟩], ⟨0, 114192⟩⟩, [16, 22], [17, 23]⟩,
      ⟨⟨![⟨0, 697⟩, ⟨0, 703⟩, ⟨0, 714⟩, ⟨0, 686⟩, ⟨0, 754⟩], ⟨0, 2082216⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 221⟩, ⟨0, 143⟩, ⟨0, 0⟩, ⟨112, 0⟩, ⟨44, 0⟩], ⟨0, 108888⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 9480⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨10596, 0⟩⟩, [24, 25, 28], [26, 27, 29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [24, 25, 26, 33, 54], [27, 28, 29, 34, 55]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 4⟩], ⟨0, 11712⟩⟩, [24, 25, 26, 27, 28, 29, 33, 34, 54, 55], [30, 31, 32, 35, 56]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4740⟩⟩, [24, 25, 26, 27, 28, 29], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 15⟩], ⟨0, 41596⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 27180⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [30, 42], [31, 43]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [30, 31, 42, 43], [32, 44]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [30, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [33, 34, 35, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨1806, 0⟩, ⟨1462, 0⟩, ⟨981, 0⟩, ⟨0, 1013⟩, ⟨32, 0⟩], ⟨1823544, 0⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 903⟩, ⟨0, 731⟩, ⟨0, 78⟩, ⟨94, 0⟩, ⟨0, 16⟩], ⟨0, 911772⟩⟩, [36, 37], [38, 39]⟩,
      ⟨⟨![⟨84, 0⟩, ⟨68, 0⟩, ⟨0, 741⟩, ⟨893, 0⟩, ⟨0, 152⟩], ⟨84816, 0⟩⟩, [36, 37], [40, 41]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 47⟩, ⟨39, 0⟩, ⟨0, 47⟩, ⟨8, 0⟩], ⟨0, 4464⟩⟩, [36, 37, 38, 39, 40, 41], [42, 43, 44]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨51, 0⟩, ⟨8, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨63612, 0⟩⟩, [36, 37, 38, 39, 40, 41], [45, 46, 47]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨21204, 0⟩⟩, [38, 39], [40, 41]⟩,
      ⟨⟨![⟨0, 2457⟩, ⟨0, 1989⟩, ⟨0, 312⟩, ⟨376, 0⟩, ⟨0, 64⟩], ⟨0, 2480868⟩⟩, [40], [41]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 4⟩], ⟨50220, 0⟩⟩, [42, 43, 44], [45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨49, 0⟩, ⟨0, 8⟩], ⟨0, 0⟩⟩, [45, 50, 57], [46, 51, 58]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 45⟩, ⟨41, 0⟩, ⟨0, 49⟩, ⟨8, 0⟩], ⟨0, 0⟩⟩, [45, 46, 57, 58], [47, 59]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨59, 0⟩, ⟨29, 0⟩, ⟨47, 0⟩], ⟨131760, 0⟩⟩, [48], [49]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 47⟩], ⟨0, 131760⟩⟩, [48, 49, 54, 55, 56], [50, 51, 57, 58, 59]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨31, 0⟩, ⟨13, 0⟩], ⟨43920, 0⟩⟩, [48, 49], [52, 53]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 1⟩, ⟨0, 31⟩, ⟨0, 13⟩], ⟨0, 43920⟩⟩, [48, 49, 50, 51, 52, 53], [54, 55, 56]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 60⟩, ⟨0, 53⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 166896⟩⟩, [48, 49, 50, 51, 52, 53], [57, 58, 59]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨57, 0⟩, ⟨53, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨166896, 0⟩⟩, [50, 51], [52, 53]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 39⟩, ⟨0, 43⟩], ⟨0, 120048⟩⟩, [52], [53]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [2, 9, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 11, 11, 12, 12, 1, 1, 1, 1, 1, 1, 13, 13, 13, 13, 13, 13, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 11, 12, 12, 1, 1, 1, 1, 1, 1, 13, 13, 13, 13, 13, 13, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [14, 15, 15, 1, 1, 1, 1, 1, 1, 13, 13, 13, 13, 13, 13, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 15, 1, 1, 1, 1, 1, 1, 13, 13, 13, 13, 13, 13, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [16, 1, 1, 1, 1, 1, 1, 13, 13, 13, 13, 13, 13, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 1, 1, 1, 1, 1, 13, 13, 13, 13, 13, 13, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [17, 18, 18, 19, 19, 20, 20, 20, 20, 20, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [18, 18, 19, 19, 20, 20, 20, 20, 20, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [14, 21, 21, 20, 20, 20, 20, 20, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [21, 21, 20, 20, 20, 20, 20, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [22, 20, 20, 20, 20, 20, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [20, 20, 20, 20, 20, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 23, 23, 24, 24, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [23, 23, 24, 24, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [16, 1, 1, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 1, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [22, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [25, 26, 26, 27, 27, 28, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [26, 26, 27, 27, 28, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [27, 32, 32, 28, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [32, 32, 28, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [26, 28, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [28, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [33, 34, 35, 35, 35, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [34, 35, 35, 35, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [35, 35, 35, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [27, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [36, 37, 37, 38, 38, 39, 39, 39, 40, 40, 40, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [37, 37, 38, 38, 39, 39, 39, 40, 40, 40, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [14, 41, 41, 39, 39, 39, 40, 40, 40, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [41, 41, 39, 39, 39, 40, 40, 40, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [42, 39, 39, 39, 40, 40, 40, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [39, 39, 39, 40, 40, 40, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [33, 34, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [34, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [44, 45, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [45, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], [46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 50], [47, 47, 48, 48, 49, 49, 49, 50, 50, 50], [44, 51, 51, 49, 49, 49, 50, 50, 50], [51, 51, 49, 49, 49, 50, 50, 50], [52, 49, 49, 49, 50, 50, 50], [49, 49, 49, 50, 50, 50], [27, 28, 47, 47, 47], [28, 47, 47, 47], [47, 47, 47], [44, 45], [45], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0065 w150MassD6Chunk0065_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨25, by decide⟩],
    161390602950985728260060282036213558722716428516550614368984923836090576817933396058061819252398939598516996680890449920⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0050Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13653, 13829, 13917, 14056, 14769, 16176], 24⟩, [⟨![2928, 2928, 2928, 2928, 2928, 3360], 5⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![562, 562, 600, 600, 600, 676], 1⟩, ⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![564, 564, 600, 600, 600, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![567, 567, 567, 567, 660, 672], 1⟩, ⟨![566, 566, 566, 566, 660, 676], 1⟩, ⟨![2924, 2924, 2924, 2924, 2924, 3380], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 3, 4], ![0, 1, 8, 9, 10, 4], ![0, 1, 11, 2, 3, 4], ![0, 1, 11, 2, 6, 4], ![0, 1, 11, 9, 3, 4], ![0, 1, 11, 9, 10, 4], ![0, 1, 11, 12, 6, 4], ![0, 1, 11, 12, 10, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 8, 3, 4, 5], ![0, 15, 8, 9, 3, 4], ![0, 15, 8, 9, 10, 4]], [
      ⟨⟨![⟨45, 0⟩, ⟨75, 0⟩, ⟨14, 0⟩, ⟨44, 0⟩, ⟨47, 0⟩], ⟨131760, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 47⟩], ⟨0, 131760⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨31, 0⟩, ⟨31, 0⟩, ⟨13, 0⟩], ⟨43920, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 31⟩, ⟨0, 31⟩, ⟨0, 13⟩], ⟨0, 43920⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 54⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 166896⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨75, 0⟩, ⟨29, 0⟩, ⟨29, 0⟩, ⟨47, 0⟩], ⟨131760, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 90⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 8⟩], ⟨0, 0⟩⟩, [3, 17], [4, 5, 18, 19]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨51, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨166896, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨49, 0⟩, ⟨0, 8⟩], ⟨0, 0⟩⟩, [4, 8, 18], [5, 9, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨31, 0⟩, ⟨13, 0⟩], ⟨43920, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨57, 0⟩, ⟨53, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨166896, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 39⟩, ⟨0, 43⟩], ⟨0, 120048⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 98⟩], ⟨0, 275232⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 8⟩], ⟨0, 0⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [9, 1, 1, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [8, 11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 13, 14, 14, 14, 14], [15, 15, 14, 14, 14, 14], [16, 14, 14, 14, 14], [14, 14, 14, 14], [17, 17, 17], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨16, by decide⟩],
    161390602950985728260060282036213558722716428516550614368984923836090576817933570282633033735784915992862435434173562880⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_misc : w150D6Packet0050Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_vertices01 : sliceAll w150D6Packet0050Packet.geometry.vertices (fastVertexTest w150D6Packet0050Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_vertices02 : sliceAll w150D6Packet0050Packet.geometry.vertices (fastVertexTest w150D6Packet0050Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_vertices03 : sliceAll w150D6Packet0050Packet.geometry.vertices (fastVertexTest w150D6Packet0050Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_vertices04 : sliceAll w150D6Packet0050Packet.geometry.vertices (fastVertexTest w150D6Packet0050Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_vertices_all : sliceLedger w150D6Packet0050Packet.geometry.vertices (fastVertexTest w150D6Packet0050Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0050_vertices01, w150D6Packet0050_vertices02, w150D6Packet0050_vertices03, w150D6Packet0050_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_vertices_all_standard : sliceLedger w150D6Packet0050Packet.geometry.vertices (w150D6Packet0050Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0050_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_planes01 : sliceAll w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_planes02 : sliceAll w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_planes03 : sliceAll w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_planes04 : sliceAll w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_planes05 : sliceAll w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_planes06 : sliceAll w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_planes_all : sliceLedger w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0050_planes01, w150D6Packet0050_planes02, w150D6Packet0050_planes03, w150D6Packet0050_planes04, w150D6Packet0050_planes05, w150D6Packet0050_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_pairs01 : sliceAll (List.range w150D6Packet0050Packet.geometry.faces.length) w150D6Packet0050Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_pairs02 : sliceAll (List.range w150D6Packet0050Packet.geometry.faces.length) w150D6Packet0050Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_pairs03 : sliceAll (List.range w150D6Packet0050Packet.geometry.faces.length) w150D6Packet0050Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_pairs04 : sliceAll (List.range w150D6Packet0050Packet.geometry.faces.length) w150D6Packet0050Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_pairs05 : sliceAll (List.range w150D6Packet0050Packet.geometry.faces.length) w150D6Packet0050Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_pairs_all : sliceLedger (List.range w150D6Packet0050Packet.geometry.faces.length) w150D6Packet0050Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0050_pairs01, w150D6Packet0050_pairs02, w150D6Packet0050_pairs03, w150D6Packet0050_pairs04, w150D6Packet0050_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_volumes01 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_volumes02 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_volumes03 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_volumes04 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_volumes05 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_volumes06 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_volumes07 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_volumes_all : sliceLedger (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0050_volumes01, w150D6Packet0050_volumes02, w150D6Packet0050_volumes03, w150D6Packet0050_volumes04, w150D6Packet0050_volumes05, w150D6Packet0050_volumes06, w150D6Packet0050_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0050 : List (ChamberPacket 5) := [w150D6Packet0050Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_checked : w150D6Packet0050.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0050_misc w150D6Packet0050_vertices_all_standard w150D6Packet0050_planes_all w150D6Packet0050_pairs_all w150D6Packet0050_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0050_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0050) 32651735040000000000000 30360781440 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0051 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3231, 3270, 4360, 4438, 4477, 5424], 7⟩, [⟨![456, 456, 634, 634, 634, 786], 1⟩, ⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨17, by decide⟩],
    161390602950985728260060282036213558722242144119921664113702567517762401429633190473781930990509989309012593432911151104⟩,
  ⟨⟨⟨![3257, 3296, 4334, 4412, 4477, 5424], 7⟩, [⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨18, by decide⟩],
    161390602950985728260060282036213558722242144119921664113702567517738456186807160960370081818210770450385033503772246016⟩,
  ⟨⟨⟨![3296, 3335, 4295, 4412, 4438, 5424], 7⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨19, by decide⟩],
    161390602950985728260060282036213558722242144119921664113599723482905880809172475386460247411649349458782935861824585728⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0051_fast : w150D6Packet0051.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0051_checked : w150D6Packet0051.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0051_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0051_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0051) 32651735040000000000000 81201779100 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0052 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5882, 5939, 7286, 7352, 7405, 9336], 12⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![507, 507, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 51⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨25, 0⟩], ⟨0, 14148⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨0, 14148⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722242144119921657373613056695245932142418703631552579002363243823639815585938800640⟩,
  ⟨⟨⟨![3576, 3594, 4155, 4182, 4209, 5484], 7⟩, [⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![507, 507, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722242144119921657373613056695245932142418877856123793485749220217985254339221913600⟩,
  ⟨⟨⟨![2762, 2879, 3674, 3752, 3895, 4638], 6⟩, [⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722242144119921664113702567516972208416374216531190908304635615858575663942680444928⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0052_fast : w150D6Packet0052.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0052_checked : w150D6Packet0052.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0052_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0052_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0052) 32651735040000000000000 135336298500 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0053 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2801, 2918, 3635, 3752, 3856, 4638], 6⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119921664113599723482139633038739530957281073898074194866973566300732784640⟩,
  ⟨⟨⟨![5360, 5549, 6608, 6674, 6859, 8550], 11⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨18936, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 65484⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 42048⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨0, 14148⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722242144119921657373613056694479684371985759202373405488788089231830446024846999552⟩,
  ⟨⟨⟨![3549, 3621, 4137, 4164, 4245, 5484], 7⟩, [⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119921657373613056694479684371985933426944619972174065626175884778130112512⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0053_fast : w150D6Packet0053.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0053_checked : w150D6Packet0053.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0053_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0053_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0053) 32651735040000000000000 216538077600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0054 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5654, 6397, 6631, 7621, 7699, 9198], 12⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 558, 558, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 7, 1, 2, 6, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722242144119921664110308714367497220954384991101769314177126852155619912844430016512⟩,
  ⟨⟨⟨![7556, 8275, 9139, 10066, 10222, 12342], 16⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 6, 7, 1, 2, 3], ![0, 6, 7, 8, 1, 3], ![0, 6, 7, 8, 9, 1], ![0, 6, 2, 3, 5, 10], ![0, 2, 3, 4, 11, 10], ![0, 2, 3, 4, 5, 10]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨37800, 0⟩⟩, [0], [6, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34296⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27456, 0⟩⟩, [1], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨17112, 0⟩⟩, [1, 2, 3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 10860⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨28368, 0⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 10860⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 15288⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1], [2, 2, 2, 3, 4, 4], [5, 5, 6, 4, 4], [7, 6, 4, 4], [6, 4, 4], [4, 4], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722242144119921664110308714367497220954429592592166372888108723135706406574035566592⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0054_fast : w150D6Packet0054.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0054_checked : w150D6Packet0054.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0054_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0054_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0054) 32651735040000000000000 1225105815960 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0055 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5315, 5956, 5995, 6844, 6922, 8568], 11⟩, [⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722242144119921664110308714367497220954429766816737587371494699530051845327318679552⟩,
  ⟨⟨⟨![4755, 5424, 5580, 6288, 6366, 7587], 10⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119921657370322047579837272287631219346861645767840746520476792568544231424⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0055_fast : w150D6Packet0055.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0055_checked : w150D6Packet0055.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0055_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0055_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0055) 32651735040000000000000 135336298500 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0056 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8658, 9438, 10389, 11124, 11334, 13857], 18⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 1, 2, 4], ![0, 6, 8, 7, 1, 2], ![0, 6, 8, 9, 10, 7], ![0, 6, 8, 9, 7, 2], ![0, 11, 8, 7, 1, 2], ![0, 11, 8, 9, 10, 7], ![0, 11, 8, 9, 7, 2], ![0, 11, 12, 13, 10, 7], ![0, 11, 12, 9, 10, 7], ![0, 11, 12, 9, 7, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 36⟩, ⟨0, 23⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 63612⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 51⟩, ⟨0, 25⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 103788⟩⟩, [1], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46872⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 23436⟩⟩, [3, 6], [4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨21, 0⟩, ⟨8, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨23436, 0⟩⟩, [4, 7, 10], [5, 8, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 37584⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨37584, 0⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 5, 5, 4, 4, 4, 4, 4, 4], [6, 6, 4, 4, 4, 4, 4, 4], [7, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 6, 8, 8, 8], [7, 8, 8, 8], [8, 8, 8], [9, 9], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0069 w150MassD6Chunk0069_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119921657370322047579837272287675820837258704478822617500563286298149781504⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0056_fast : w150D6Packet0056.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0056_checked : w150D6Packet0056.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0056_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0056_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0056) 32651735040000000000000 738547363080 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0057 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8397, 9147, 9525, 10386, 10518, 13227], 17⟩, [⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 1, 6, 7, 2, 5], ![0, 1, 6, 7, 8, 9], ![0, 1, 6, 7, 5, 9], ![0, 10, 2, 3, 4, 5], ![0, 11, 1, 6, 8, 9]], [
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨25, 0⟩], ⟨45144, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 21708⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 3, 4], [6]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨45144, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12834⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 13950⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨8220, 0⟩⟩, [5], [6]⟩]⟩,
    [[0, 0, 0, 0, 1, 2], [3, 3, 3, 1, 2], [4, 5, 1, 2], [6, 1, 2], [1, 2], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0070 w150MassD6Chunk0070_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921657370322047579837272287675995061829918962208593894908725051432894464⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0057_fast : w150D6Packet0057.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0057_checked : w150D6Packet0057.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0057_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0057_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0057) 32651735040000000000000 199645500060 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0058 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6616, 8145, 8497, 8673, 8905, 9564], 14⟩, [⟨![456, 617, 617, 617, 617, 676], 1⟩, ⟨![456, 600, 600, 600, 600, 744], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 600, 600, 600, 660, 684], 1⟩, ⟨![1368, 1808, 1808, 1808, 1980, 2028], 3⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 9, 2]], [
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨51, 0⟩], ⟨134316, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩], ⟨134316, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨134316, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨44772, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0071 w150MassD6Chunk0071_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748697820515441255145720856431573848021554184856690832573464576⟩,
  ⟨⟨⟨![2796, 3420, 3600, 3690, 3840, 4254], 6⟩, [⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![456, 600, 600, 600, 600, 744], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 600, 600, 600, 660, 684], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0072 w150MassD6Chunk0072_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710374718912028507248528010420263354386389558572561387749376⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0058_fast : w150D6Packet0058.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0058_checked : w150D6Packet0058.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0058_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0058_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0058) 32651735040000000000000 1421105964800 = true := by decide +kernel

end Goldbach.DS7.Finite

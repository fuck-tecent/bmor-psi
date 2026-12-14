import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data030

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data064 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0246Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10420, 12252, 13144, 13590, 14664, 15130], 22⟩, [⟨![1368, 1796, 1796, 1796, 2016, 2028], 3⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![456, 600, 600, 600, 668, 676], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![456, 600, 600, 600, 660, 684], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 8, 7, 3, 6], ![0, 4, 5, 9, 10, 11], ![0, 4, 5, 9, 10, 12], ![0, 4, 5, 9, 13, 12], ![0, 4, 9, 10, 12, 14], ![0, 4, 9, 13, 12, 14], ![0, 4, 9, 13, 15, 14], ![0, 16, 1, 2, 4, 5], ![0, 16, 4, 5, 10, 11], ![0, 16, 4, 5, 10, 12], ![0, 16, 4, 10, 12, 14], ![0, 16, 1, 4, 5, 11], ![0, 17, 4, 5, 13, 12], ![0, 17, 4, 13, 12, 14], ![0, 17, 4, 13, 15, 14], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 5], ![0, 17, 2, 7, 3, 6], ![0, 17, 16, 2, 4, 5], ![0, 17, 16, 4, 5, 12], ![0, 17, 16, 4, 12, 14], ![0, 17, 18, 2, 3, 4], ![0, 17, 18, 2, 7, 3], ![0, 17, 18, 4, 15, 14], ![0, 17, 18, 16, 2, 7], ![0, 17, 18, 16, 19, 7], ![0, 17, 18, 16, 2, 4], ![0, 17, 18, 16, 4, 14]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨172, 0⟩], ⟨72480, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨172, 0⟩], ⟨72480, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨172, 0⟩], ⟨60624, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨52, 0⟩, ⟨3, 0⟩], ⟨99000, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 18120⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨26, 0⟩, ⟨23, 0⟩], ⟨70416, 0⟩⟩, [0, 1, 2, 3], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [4, 11], [5, 6, 12]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [4, 5, 6, 11, 12, 15, 22], [7, 8, 9, 13, 16, 17, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 6060⟩⟩, [4, 5, 6, 7, 8, 9, 15, 16, 17, 26], [10, 11, 12, 13, 14, 21, 22, 23, 29, 30]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 79452⟩⟩, [4, 5, 6, 7, 8, 9], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩], ⟨113796, 0⟩⟩, [5, 7], [6, 8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨113796, 0⟩⟩, [8, 16], [9, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨4, 0⟩, ⟨0, 185⟩], ⟨0, 70440⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨387, 0⟩, ⟨387, 0⟩, ⟨0, 0⟩, ⟨0, 1849⟩], ⟨0, 795576⟩⟩, [10], [14]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨46, 0⟩], ⟨40404, 0⟩⟩, [10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 129⟩, ⟨0, 129⟩, ⟨0, 129⟩, ⟨0, 43⟩], ⟨0, 313932⟩⟩, [11, 12, 13], [14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 6516⟩⟩, [15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 46⟩, ⟨0, 44⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 79452⟩⟩, [15, 16, 17], [24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 8⟩], ⟨0, 59424⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨10992, 0⟩⟩, [18, 19, 24], [20, 25]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨7428, 0⟩⟩, [18, 19, 20, 24, 25], [21, 22, 23, 29, 30]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨24, 0⟩, ⟨23, 0⟩], ⟨70416, 0⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨129, 0⟩, ⟨129, 0⟩, ⟨129, 0⟩, ⟨43, 0⟩], ⟨313932, 0⟩⟩, [21, 29], [22, 23, 30]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨46, 0⟩], ⟨40404, 0⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨6516, 0⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨23, 0⟩], ⟨70416, 0⟩⟩, [24, 25], [27, 28]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 26484⟩⟩, [26], [27, 28]⟩,
      ⟨⟨![⟨78, 0⟩, ⟨72, 0⟩, ⟨72, 0⟩, ⟨72, 0⟩, ⟨115, 0⟩], ⟨242160, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 46⟩], ⟨0, 40404⟩⟩, [27, 28], [29, 30]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 12, 12, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [6, 7, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [7, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [7, 7, 16, 16, 16, 8, 8, 8, 17, 17, 17, 17, 17, 17, 17], [11, 16, 16, 16, 8, 8, 8, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 8, 8, 8, 17, 17, 17, 17, 17, 17, 17], [18, 19, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21], [19, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21], [20, 20, 20, 21, 21, 21, 21, 21, 21, 21], [22, 22, 23, 23, 23, 23, 23, 23, 23], [7, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23], [19, 24, 25, 25, 20, 20], [24, 25, 25, 20, 20], [26, 26, 8, 8], [27, 28, 28], [28, 28], [22], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347981691429725552762985917294926089314278077153311264657109588504991055311850700800⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_misc : w150D6Packet0246Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_vertices01 : sliceAll w150D6Packet0246Packet.geometry.vertices (fastVertexTest w150D6Packet0246Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_vertices02 : sliceAll w150D6Packet0246Packet.geometry.vertices (fastVertexTest w150D6Packet0246Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_vertices03 : sliceAll w150D6Packet0246Packet.geometry.vertices (fastVertexTest w150D6Packet0246Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_vertices04 : sliceAll w150D6Packet0246Packet.geometry.vertices (fastVertexTest w150D6Packet0246Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_vertices05 : sliceAll w150D6Packet0246Packet.geometry.vertices (fastVertexTest w150D6Packet0246Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_vertices_all : sliceLedger w150D6Packet0246Packet.geometry.vertices (fastVertexTest w150D6Packet0246Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0246_vertices01, w150D6Packet0246_vertices02, w150D6Packet0246_vertices03, w150D6Packet0246_vertices04, w150D6Packet0246_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_vertices_all_standard : sliceLedger w150D6Packet0246Packet.geometry.vertices (w150D6Packet0246Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0246_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_planes01 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_planes02 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_planes03 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_planes04 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_planes05 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_planes06 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_planes07 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_planes08 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_planes09 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_planes10 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 27 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_planes_all : sliceLedger w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0246_planes01, w150D6Packet0246_planes02, w150D6Packet0246_planes03, w150D6Packet0246_planes04, w150D6Packet0246_planes05, w150D6Packet0246_planes06, w150D6Packet0246_planes07, w150D6Packet0246_planes08, w150D6Packet0246_planes09, w150D6Packet0246_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_pairs01 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_pairs02 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_pairs03 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_pairs04 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_pairs05 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_pairs06 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_pairs07 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_pairs08 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 28 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_pairs_all : sliceLedger (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0246_pairs01, w150D6Packet0246_pairs02, w150D6Packet0246_pairs03, w150D6Packet0246_pairs04, w150D6Packet0246_pairs05, w150D6Packet0246_pairs06, w150D6Packet0246_pairs07, w150D6Packet0246_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volumes01 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volumes02 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volumes03 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volumes04 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volumes05 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volumes06 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volumes07 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volumes08 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volumes09 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volumes10 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volumes11 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volumes_all : sliceLedger (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0246_volumes01, w150D6Packet0246_volumes02, w150D6Packet0246_volumes03, w150D6Packet0246_volumes04, w150D6Packet0246_volumes05, w150D6Packet0246_volumes06, w150D6Packet0246_volumes07, w150D6Packet0246_volumes08, w150D6Packet0246_volumes09, w150D6Packet0246_volumes10, w150D6Packet0246_volumes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0246 : List (ChamberPacket 5) := [w150D6Packet0246Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_checked : w150D6Packet0246.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0246_misc w150D6Packet0246_vertices_all_standard w150D6Packet0246_planes_all w150D6Packet0246_pairs_all w150D6Packet0246_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0246_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0246) 32651735040000000000000 1772666860800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0247Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7650, 8646, 9354, 9852, 10656, 11442], 16⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 11, 12, 4], ![0, 13, 1, 6, 7, 4], ![0, 13, 1, 6, 3, 4], ![0, 13, 1, 2, 3, 4], ![0, 13, 10, 2, 3, 4], ![0, 13, 10, 11, 3, 4], ![0, 13, 10, 11, 12, 4], ![0, 13, 14, 6, 7, 4], ![0, 13, 14, 6, 3, 4], ![0, 13, 14, 11, 3, 4], ![0, 13, 14, 11, 12, 4], ![0, 13, 14, 15, 7, 4], ![0, 13, 14, 15, 12, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨11304, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 8, 9, 10, 14, 15, 18], [4, 5, 6, 7, 11, 12, 13, 16, 17, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨9480, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨15, 0⟩], ⟨0, 9480⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16944⟩⟩, [5, 11], [6, 7, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [6, 12, 16], [7, 13, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨10560, 0⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨9648, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 26136⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 10104⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 27960⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 11016⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 1, 1, 1, 11, 11, 11, 11, 11, 11], [10, 1, 1, 1, 11, 11, 11, 11, 11, 11], [1, 1, 1, 11, 11, 11, 11, 11, 11], [7, 7, 12, 12, 12, 12, 12, 12], [8, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12], [9, 1, 1, 13, 13], [1, 1, 13, 13], [8, 14, 14], [14, 14], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0365 w150MassD6Chunk0365_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0365 w150MassD6Chunk0365_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0365 w150MassD6Chunk0365_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0365 w150MassD6Chunk0365_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0365 w150MassD6Chunk0365_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0365 w150MassD6Chunk0365_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0366 w150MassD6Chunk0366_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0366 w150MassD6Chunk0366_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0366 w150MassD6Chunk0366_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0366 w150MassD6Chunk0366_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0366 w150MassD6Chunk0366_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0367 w150MassD6Chunk0367_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0367 w150MassD6Chunk0367_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0367 w150MassD6Chunk0367_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0367 w150MassD6Chunk0367_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0367 w150MassD6Chunk0367_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901347981691429725552762985917294926092237281351815117101064440568311329426490125189120⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_misc : w150D6Packet0247Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_vertices01 : sliceAll w150D6Packet0247Packet.geometry.vertices (fastVertexTest w150D6Packet0247Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_vertices02 : sliceAll w150D6Packet0247Packet.geometry.vertices (fastVertexTest w150D6Packet0247Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_vertices03 : sliceAll w150D6Packet0247Packet.geometry.vertices (fastVertexTest w150D6Packet0247Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_vertices04 : sliceAll w150D6Packet0247Packet.geometry.vertices (fastVertexTest w150D6Packet0247Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_vertices_all : sliceLedger w150D6Packet0247Packet.geometry.vertices (fastVertexTest w150D6Packet0247Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0247_vertices01, w150D6Packet0247_vertices02, w150D6Packet0247_vertices03, w150D6Packet0247_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_vertices_all_standard : sliceLedger w150D6Packet0247Packet.geometry.vertices (w150D6Packet0247Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0247_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_planes01 : sliceAll w150D6Packet0247Packet.geometry.planes (fun G => G.check w150D6Packet0247Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_planes02 : sliceAll w150D6Packet0247Packet.geometry.planes (fun G => G.check w150D6Packet0247Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_planes03 : sliceAll w150D6Packet0247Packet.geometry.planes (fun G => G.check w150D6Packet0247Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_planes04 : sliceAll w150D6Packet0247Packet.geometry.planes (fun G => G.check w150D6Packet0247Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_planes05 : sliceAll w150D6Packet0247Packet.geometry.planes (fun G => G.check w150D6Packet0247Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_planes_all : sliceLedger w150D6Packet0247Packet.geometry.planes (fun G => G.check w150D6Packet0247Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0247_planes01, w150D6Packet0247_planes02, w150D6Packet0247_planes03, w150D6Packet0247_planes04, w150D6Packet0247_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_pairs01 : sliceAll (List.range w150D6Packet0247Packet.geometry.faces.length) w150D6Packet0247Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_pairs02 : sliceAll (List.range w150D6Packet0247Packet.geometry.faces.length) w150D6Packet0247Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_pairs03 : sliceAll (List.range w150D6Packet0247Packet.geometry.faces.length) w150D6Packet0247Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_pairs04 : sliceAll (List.range w150D6Packet0247Packet.geometry.faces.length) w150D6Packet0247Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_pairs05 : sliceAll (List.range w150D6Packet0247Packet.geometry.faces.length) w150D6Packet0247Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_pairs_all : sliceLedger (List.range w150D6Packet0247Packet.geometry.faces.length) w150D6Packet0247Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0247_pairs01, w150D6Packet0247_pairs02, w150D6Packet0247_pairs03, w150D6Packet0247_pairs04, w150D6Packet0247_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_volumes01 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_volumes02 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_volumes03 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_volumes04 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_volumes05 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_volumes06 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_volumes07 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_volumes_all : sliceLedger (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0247_volumes01, w150D6Packet0247_volumes02, w150D6Packet0247_volumes03, w150D6Packet0247_volumes04, w150D6Packet0247_volumes05, w150D6Packet0247_volumes06, w150D6Packet0247_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0247 : List (ChamberPacket 5) := [w150D6Packet0247Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_checked : w150D6Packet0247.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0247_misc w150D6Packet0247_vertices_all_standard w150D6Packet0247_planes_all w150D6Packet0247_pairs_all w150D6Packet0247_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0247_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0247) 32651735040000000000000 1331935488000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0248Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10590, 11700, 12978, 13086, 14652, 16194], 22⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 3, 4, 5, 8], ![0, 1, 3, 4, 9, 8], ![0, 1, 3, 6, 5, 8], ![0, 1, 3, 6, 10, 8], ![0, 1, 3, 11, 9, 8], ![0, 1, 3, 11, 10, 8], ![0, 1, 12, 6, 5, 8], ![0, 1, 12, 6, 10, 8], ![0, 1, 12, 7, 6, 5], ![0, 13, 12, 6, 5, 8], ![0, 13, 12, 6, 10, 8], ![0, 13, 12, 7, 6, 5], ![0, 13, 14, 15, 16, 12], ![0, 13, 15, 12, 6, 10], ![0, 13, 15, 12, 7, 6], ![0, 13, 15, 17, 12, 10], ![0, 13, 15, 17, 16, 12], ![0, 13, 15, 17, 6, 10], ![0, 18, 1, 3, 6, 10], ![0, 18, 1, 3, 11, 10], ![0, 18, 1, 12, 6, 10], ![0, 18, 1, 12, 7, 6], ![0, 18, 1, 2, 3, 6], ![0, 18, 1, 2, 7, 6], ![0, 18, 19, 1, 11, 10], ![0, 18, 19, 1, 12, 10], ![0, 18, 19, 20, 1, 12], ![0, 18, 19, 20, 16, 12], ![0, 18, 19, 17, 12, 10], ![0, 18, 19, 17, 16, 12], ![0, 18, 19, 3, 6, 10], ![0, 18, 19, 3, 11, 10], ![0, 18, 19, 17, 6, 10], ![0, 18, 15, 12, 6, 10], ![0, 18, 15, 12, 7, 6], ![0, 18, 15, 17, 12, 10], ![0, 18, 15, 17, 16, 12], ![0, 18, 15, 17, 6, 10], ![0, 21, 14, 15, 16, 12], ![0, 21, 18, 15, 16, 12], ![0, 21, 18, 20, 1, 12], ![0, 21, 18, 20, 16, 12]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨15, 0⟩], ⟨0, 9480⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨15, 0⟩], ⟨0, 11304⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [41, 42, 43, 44]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨0, 4116⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 195⟩, ⟨0, 0⟩, ⟨0, 255⟩, ⟨195, 0⟩], ⟨0, 132168⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 14916⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 10392⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨120, 0⟩, ⟨0, 195⟩, ⟨0, 416⟩, ⟨289, 0⟩, ⟨0, 221⟩], ⟨0, 263880⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 10800⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 8472⟩⟩, [9, 12], [10, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨3288, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 2232⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [12, 13, 14], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 11880⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [41, 42, 43, 44]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨51624, 0⟩⟩, [15], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨36120, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 37032⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [16, 17], [20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 37944⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 47⟩], ⟨0, 65316⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨242, 0⟩], ⟨182160, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩], ⟨56736, 0⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47340⟩⟩, [21, 22, 23, 24, 25, 26, 36, 37], [27, 28, 29, 30, 31, 32, 38, 39]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [21, 22, 23, 24, 25, 26], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 1⟩], ⟨0, 18720⟩⟩, [21, 22, 23, 24, 25, 26], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨240, 0⟩, ⟨136, 0⟩, ⟨136, 0⟩, ⟨136, 0⟩], ⟨371880, 0⟩⟩, [23, 36], [24, 37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨37440, 0⟩⟩, [23, 24], [25, 26]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨4824, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 29364⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 49164⟩⟩, [27, 28], [29, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [27, 28, 29, 43], [30, 31, 32, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [27, 28, 29, 30, 31, 32], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨16, 0⟩], ⟨28620, 0⟩⟩, [27, 28, 29, 30, 31, 32], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨28872, 0⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [33], [34]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨15, 0⟩], ⟨0, 9072⟩⟩, [33, 34], [35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨16, 0⟩], ⟨9648, 0⟩⟩, [33, 34, 35], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 480⟩, ⟨0, 47⟩, ⟨0, 497⟩, ⟨0, 272⟩], ⟨0, 743760⟩⟩, [36, 37], [40]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 240⟩, ⟨0, 136⟩, ⟨0, 136⟩, ⟨0, 136⟩], ⟨0, 385560⟩⟩, [38], [39]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨480, 0⟩, ⟨497, 0⟩, ⟨47, 0⟩, ⟨272, 0⟩], ⟨771120, 0⟩⟩, [38, 39], [40]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨2484, 0⟩⟩, [41], [42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨252, 0⟩⟩, [42], [43, 44]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [7, 8, 8, 9, 9, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [8, 8, 9, 9, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [11, 7, 7, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [7, 7, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [12, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [13, 14, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [14, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [13, 15, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [15, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [20, 20, 20, 20, 20, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [21, 22, 22, 23, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [22, 22, 23, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [24, 25, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [25, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [26, 27, 27, 28, 28, 29, 29, 29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32], [27, 27, 28, 28, 29, 29, 29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32], [33, 34, 34, 29, 29, 29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32], [34, 34, 29, 29, 29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32], [35, 29, 29, 29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32], [29, 29, 29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32], [36, 37, 37, 38, 38, 39, 39, 39, 40, 40, 40, 40, 40, 32, 32, 32, 32], [37, 37, 38, 38, 39, 39, 39, 40, 40, 40, 40, 40, 32, 32, 32, 32], [38, 41, 41, 39, 39, 39, 40, 40, 40, 40, 40, 32, 32, 32, 32], [41, 41, 39, 39, 39, 40, 40, 40, 40, 40, 32, 32, 32, 32], [42, 39, 39, 39, 40, 40, 40, 40, 40, 32, 32, 32, 32], [39, 39, 39, 40, 40, 40, 40, 40, 32, 32, 32, 32], [43, 44, 45, 45, 45, 45, 45, 32, 32, 32, 32], [44, 45, 45, 45, 45, 45, 32, 32, 32, 32], [45, 45, 45, 45, 45, 32, 32, 32, 32], [33, 29, 29, 46, 32, 32, 32, 32], [29, 29, 46, 32, 32, 32, 32], [47, 48, 32, 32, 32, 32], [48, 32, 32, 32, 32], [32, 32, 32, 32], [49, 49, 49], [50, 50], [38], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0369 w150MassD6Chunk0369_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0369 w150MassD6Chunk0369_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0369 w150MassD6Chunk0369_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0369 w150MassD6Chunk0369_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0369 w150MassD6Chunk0369_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0370 w150MassD6Chunk0370_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0370 w150MassD6Chunk0370_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0370 w150MassD6Chunk0370_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0370 w150MassD6Chunk0370_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0370 w150MassD6Chunk0370_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0371 w150MassD6Chunk0371_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0371 w150MassD6Chunk0371_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0371 w150MassD6Chunk0371_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0371 w150MassD6Chunk0371_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0371 w150MassD6Chunk0371_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0372 w150MassD6Chunk0372_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0372 w150MassD6Chunk0372_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0372 w150MassD6Chunk0372_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0372 w150MassD6Chunk0372_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0372 w150MassD6Chunk0372_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0373 w150MassD6Chunk0373_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0373 w150MassD6Chunk0373_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0373 w150MassD6Chunk0373_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0373 w150MassD6Chunk0373_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0373 w150MassD6Chunk0373_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0374 w150MassD6Chunk0374_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0374 w150MassD6Chunk0374_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0374 w150MassD6Chunk0374_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0374 w150MassD6Chunk0374_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0374 w150MassD6Chunk0374_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0375 w150MassD6Chunk0375_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0375 w150MassD6Chunk0375_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0375 w150MassD6Chunk0375_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0375 w150MassD6Chunk0375_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0375 w150MassD6Chunk0375_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347981691429725552762985917294926092237325953305514159775422439291415920219730739200⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_misc : w150D6Packet0248Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_vertices01 : sliceAll w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_vertices02 : sliceAll w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_vertices03 : sliceAll w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_vertices04 : sliceAll w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_vertices05 : sliceAll w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_vertices06 : sliceAll w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 20 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_vertices_all : sliceLedger w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0248_vertices01, w150D6Packet0248_vertices02, w150D6Packet0248_vertices03, w150D6Packet0248_vertices04, w150D6Packet0248_vertices05, w150D6Packet0248_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_vertices_all_standard : sliceLedger w150D6Packet0248Packet.geometry.vertices (w150D6Packet0248Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0248_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes01 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes02 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes03 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes04 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes05 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes06 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes07 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes08 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes09 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes10 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes11 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes12 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes13 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes14 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes15 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes16 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes17 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_planes_all : sliceLedger w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0248_planes01, w150D6Packet0248_planes02, w150D6Packet0248_planes03, w150D6Packet0248_planes04, w150D6Packet0248_planes05, w150D6Packet0248_planes06, w150D6Packet0248_planes07, w150D6Packet0248_planes08, w150D6Packet0248_planes09, w150D6Packet0248_planes10, w150D6Packet0248_planes11, w150D6Packet0248_planes12, w150D6Packet0248_planes13, w150D6Packet0248_planes14, w150D6Packet0248_planes15, w150D6Packet0248_planes16, w150D6Packet0248_planes17] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs01 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs02 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs03 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs04 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs05 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs06 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs07 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs08 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs09 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs10 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs11 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs12 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 44 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_pairs_all : sliceLedger (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0248_pairs01, w150D6Packet0248_pairs02, w150D6Packet0248_pairs03, w150D6Packet0248_pairs04, w150D6Packet0248_pairs05, w150D6Packet0248_pairs06, w150D6Packet0248_pairs07, w150D6Packet0248_pairs08, w150D6Packet0248_pairs09, w150D6Packet0248_pairs10, w150D6Packet0248_pairs11, w150D6Packet0248_pairs12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes01 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes02 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes03 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes04 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes05 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes06 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes07 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes08 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes09 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes10 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes11 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes12 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes13 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes14 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes15 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volumes_all : sliceLedger (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0248_volumes01, w150D6Packet0248_volumes02, w150D6Packet0248_volumes03, w150D6Packet0248_volumes04, w150D6Packet0248_volumes05, w150D6Packet0248_volumes06, w150D6Packet0248_volumes07, w150D6Packet0248_volumes08, w150D6Packet0248_volumes09, w150D6Packet0248_volumes10, w150D6Packet0248_volumes11, w150D6Packet0248_volumes12, w150D6Packet0248_volumes13, w150D6Packet0248_volumes14, w150D6Packet0248_volumes15] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0248 : List (ChamberPacket 5) := [w150D6Packet0248Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_checked : w150D6Packet0248.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0248_misc w150D6Packet0248_vertices_all_standard w150D6Packet0248_planes_all w150D6Packet0248_pairs_all w150D6Packet0248_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0248_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0248) 32651735040000000000000 432655084800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0249Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9918, 11172, 11262, 11334, 13320, 14994], 20⟩, [⟨![456, 566, 566, 566, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 562, 562, 562, 672, 786], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 8], ![0, 1, 2, 6, 4, 8], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 10, 4, 5], ![0, 1, 9, 10, 11, 5], ![0, 1, 12, 6, 3, 4], ![0, 1, 12, 6, 7, 8], ![0, 1, 12, 6, 4, 8], ![0, 1, 12, 9, 3, 4], ![0, 1, 12, 9, 10, 4], ![0, 1, 12, 13, 7, 8], ![0, 1, 12, 13, 14, 8], ![0, 1, 12, 10, 4, 8], ![0, 1, 12, 10, 14, 8], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 3, 4], ![0, 15, 2, 6, 7, 8], ![0, 15, 2, 6, 4, 8], ![0, 15, 16, 3, 4, 5], ![0, 15, 16, 2, 4, 5], ![0, 15, 16, 2, 4, 8], ![0, 15, 16, 17, 2, 8], ![0, 18, 9, 3, 4, 5], ![0, 18, 9, 10, 4, 5], ![0, 18, 9, 10, 11, 5], ![0, 18, 16, 3, 4, 5], ![0, 18, 1, 2, 4, 5], ![0, 18, 1, 2, 4, 8], ![0, 18, 1, 10, 4, 5], ![0, 18, 1, 10, 11, 5], ![0, 18, 1, 10, 4, 8], ![0, 18, 1, 10, 14, 8], ![0, 18, 19, 1, 2, 8], ![0, 18, 19, 1, 14, 8], ![0, 18, 19, 17, 2, 8], ![0, 18, 16, 2, 4, 5], ![0, 18, 16, 2, 4, 8], ![0, 18, 16, 17, 2, 8]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨32, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨37272, 0⟩⟩, [0, 16], [1, 2, 3, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 13704⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0, 1, 2, 3], [7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 47⟩], ⟨0, 80136⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 16⟩, ⟨16, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7752⟩⟩, [1, 7, 17], [2, 8, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [1, 7, 17], [3, 9, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨912, 0⟩⟩, [2, 8, 12, 13, 18], [3, 9, 14, 15, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 47⟩, ⟨0, 30⟩, ⟨0, 60⟩], ⟨0, 88716⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨60, 0⟩, ⟨30, 0⟩, ⟨47, 0⟩], ⟨80136, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 44358⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 4824⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1572⟩⟩, [7, 8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [7, 8, 9, 10, 28, 29, 34], [11, 14, 15, 32, 33, 35]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 30⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨0, 4284⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨9396, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨252, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 10404⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 32⟩], ⟨0, 74544⟩⟩, [16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 47⟩], ⟨0, 24888⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 6036⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 4⟩, ⟨0, 34⟩], ⟨0, 81996⟩⟩, [20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 81996⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 49⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 81996⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 55⟩, ⟨47, 0⟩], ⟨0, 30360⟩⟩, [24, 25, 26], [27]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [24, 25, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 81⟩, ⟨13, 0⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 83820⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨21, 0⟩, ⟨47, 0⟩, ⟨34, 0⟩, ⟨0, 26⟩], ⟨44220, 0⟩⟩, [28, 29], [30, 31]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 21⟩, ⟨0, 47⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 83820⟩⟩, [28, 29, 30, 31, 32, 33], [34, 35, 36]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨0, 26⟩], ⟨44220, 0⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [30, 31], [32, 33]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨0, 60⟩], ⟨0, 100980⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩, ⟨60, 0⟩], ⟨100980, 0⟩⟩, [34, 35, 36], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨13, 0⟩, ⟨0, 68⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [37], [38]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨13, 0⟩, ⟨0, 47⟩, ⟨0, 68⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [37, 38], [39]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 12, 12, 13, 13, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 12, 12, 13, 13, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 13, 13, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 15, 15, 16, 16, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [15, 15, 16, 16, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [17, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [18, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 0, 19, 5, 5, 5, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [6, 7, 19, 5, 5, 5, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [8, 19, 5, 5, 5, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [19, 5, 5, 5, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 22, 22, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 24, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [24, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 25, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [28, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [29, 30, 30, 14, 14, 31, 31, 31, 32, 32, 32], [30, 30, 14, 14, 31, 31, 31, 32, 32, 32], [33, 34, 34, 31, 31, 31, 32, 32, 32], [34, 34, 31, 31, 31, 32, 32, 32], [35, 31, 31, 31, 32, 32, 32], [31, 31, 31, 32, 32, 32], [14, 32, 36, 36, 36], [32, 36, 36, 36], [36, 36, 36], [37, 38], [38], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347981691429725552762985917294926092237326127530085374258808415685761358973013852160⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_misc : w150D6Packet0249Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_vertices01 : sliceAll w150D6Packet0249Packet.geometry.vertices (fastVertexTest w150D6Packet0249Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_vertices02 : sliceAll w150D6Packet0249Packet.geometry.vertices (fastVertexTest w150D6Packet0249Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_vertices03 : sliceAll w150D6Packet0249Packet.geometry.vertices (fastVertexTest w150D6Packet0249Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_vertices04 : sliceAll w150D6Packet0249Packet.geometry.vertices (fastVertexTest w150D6Packet0249Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_vertices05 : sliceAll w150D6Packet0249Packet.geometry.vertices (fastVertexTest w150D6Packet0249Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_vertices_all : sliceLedger w150D6Packet0249Packet.geometry.vertices (fastVertexTest w150D6Packet0249Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0249_vertices01, w150D6Packet0249_vertices02, w150D6Packet0249_vertices03, w150D6Packet0249_vertices04, w150D6Packet0249_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_vertices_all_standard : sliceLedger w150D6Packet0249Packet.geometry.vertices (w150D6Packet0249Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0249_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes01 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes02 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes03 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes04 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes05 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes06 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes07 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes08 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes09 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes10 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes11 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes12 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes13 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_planes_all : sliceLedger w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0249_planes01, w150D6Packet0249_planes02, w150D6Packet0249_planes03, w150D6Packet0249_planes04, w150D6Packet0249_planes05, w150D6Packet0249_planes06, w150D6Packet0249_planes07, w150D6Packet0249_planes08, w150D6Packet0249_planes09, w150D6Packet0249_planes10, w150D6Packet0249_planes11, w150D6Packet0249_planes12, w150D6Packet0249_planes13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_pairs01 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_pairs02 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_pairs03 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_pairs04 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_pairs05 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_pairs06 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_pairs07 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_pairs08 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_pairs09 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_pairs10 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_pairs_all : sliceLedger (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0249_pairs01, w150D6Packet0249_pairs02, w150D6Packet0249_pairs03, w150D6Packet0249_pairs04, w150D6Packet0249_pairs05, w150D6Packet0249_pairs06, w150D6Packet0249_pairs07, w150D6Packet0249_pairs08, w150D6Packet0249_pairs09, w150D6Packet0249_pairs10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes01 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes02 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes03 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes04 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes05 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes06 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes07 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes08 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes09 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes10 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes11 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes12 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes13 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes14 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volumes_all : sliceLedger (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0249_volumes01, w150D6Packet0249_volumes02, w150D6Packet0249_volumes03, w150D6Packet0249_volumes04, w150D6Packet0249_volumes05, w150D6Packet0249_volumes06, w150D6Packet0249_volumes07, w150D6Packet0249_volumes08, w150D6Packet0249_volumes09, w150D6Packet0249_volumes10, w150D6Packet0249_volumes11, w150D6Packet0249_volumes12, w150D6Packet0249_volumes13, w150D6Packet0249_volumes14] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0249 : List (ChamberPacket 5) := [w150D6Packet0249Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_checked : w150D6Packet0249.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0249_misc w150D6Packet0249_vertices_all_standard w150D6Packet0249_planes_all w150D6Packet0249_pairs_all w150D6Packet0249_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0249_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0249) 32651735040000000000000 30340396800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0250Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11522, 12206, 13142, 15478, 15984, 18068], 24⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 11, 7, 5], ![0, 1, 8, 11, 10, 5], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 9, 4, 5], ![0, 1, 12, 9, 10, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 14, 2, 3, 4], ![0, 13, 14, 2, 6, 4], ![0, 13, 14, 15, 6, 4], ![0, 13, 14, 15, 16, 4], ![0, 13, 14, 17, 3, 4], ![0, 13, 14, 17, 16, 4], ![0, 13, 18, 3, 4, 5], ![0, 13, 18, 17, 3, 4], ![0, 13, 18, 17, 16, 4], ![0, 19, 12, 3, 4, 5], ![0, 19, 12, 9, 4, 5], ![0, 19, 12, 9, 10, 5], ![0, 19, 20, 12, 3, 4], ![0, 19, 20, 12, 9, 4], ![0, 19, 20, 21, 9, 4], ![0, 19, 20, 21, 16, 4], ![0, 19, 20, 17, 3, 4], ![0, 19, 20, 17, 16, 4], ![0, 19, 18, 3, 4, 5], ![0, 19, 18, 17, 3, 4], ![0, 19, 18, 17, 16, 4], ![0, 22, 1, 2, 3, 4], ![0, 22, 1, 2, 6, 4], ![0, 22, 1, 12, 3, 4], ![0, 22, 1, 12, 9, 4], ![0, 22, 1, 8, 6, 4], ![0, 22, 1, 8, 9, 4], ![0, 22, 23, 8, 6, 4], ![0, 22, 23, 8, 9, 4], ![0, 22, 23, 15, 6, 4], ![0, 22, 23, 15, 16, 4], ![0, 22, 23, 21, 9, 4], ![0, 22, 23, 21, 16, 4], ![0, 22, 14, 2, 3, 4], ![0, 22, 14, 2, 6, 4], ![0, 22, 14, 15, 6, 4], ![0, 22, 14, 15, 16, 4], ![0, 22, 14, 17, 3, 4], ![0, 22, 14, 17, 16, 4], ![0, 22, 20, 12, 3, 4], ![0, 22, 20, 12, 9, 4], ![0, 22, 20, 21, 9, 4], ![0, 22, 20, 21, 16, 4], ![0, 22, 20, 17, 3, 4], ![0, 22, 20, 17, 16, 4]], [
      ⟨⟨![⟨83, 0⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨203, 0⟩, ⟨203, 0⟩], ⟨251832, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 9⟩], ⟨9384, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨0, 43⟩], ⟨0, 26472⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 36, 37, 38, 39, 40, 41, 42, 43, 46, 54, 55, 56], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 30, 31, 32, 33, 34, 35, 44, 45, 47, 48, 49, 50, 51, 52, 53, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨83, 0⟩, ⟨8, 0⟩, ⟨0, 112⟩, ⟨203, 0⟩, ⟨203, 0⟩], ⟨251832, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 4272⟩⟩, [3, 4, 7, 40, 42, 44, 45], [5, 6, 8, 41, 43, 46, 47]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 9⟩], ⟨9384, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 81⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨0, 185⟩, ⟨0, 117⟩], ⟨0, 198888⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨0, 35⟩], ⟨840, 0⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨81, 0⟩, ⟨16, 0⟩, ⟨0, 88⟩, ⟨185, 0⟩, ⟨117, 0⟩], ⟨198888, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 35⟩], ⟨840, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨169, 0⟩, ⟨0, 26⟩, ⟨0, 26⟩, ⟨229, 0⟩, ⟨0, 26⟩], ⟨184056, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22776⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 12432⟩⟩, [12, 13, 14], [21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 15936⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨169, 0⟩, ⟨4, 0⟩, ⟨0, 56⟩, ⟨229, 0⟩, ⟨0, 26⟩], ⟨184056, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 43⟩, ⟨0, 13⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 78792⟩⟩, [15, 36, 48], [16, 37, 49]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 20136⟩⟩, [15, 16, 48, 49], [17, 18, 50, 51]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨0, 11⟩, ⟨6, 0⟩], ⟨0, 2088⟩⟩, [15, 16, 48, 49], [19, 20, 52, 53]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩], ⟨0, 11112⟩⟩, [17, 44, 50], [18, 45, 51]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [17, 18, 42, 43, 44, 45, 46, 47, 50, 51], [19, 20, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [19, 22, 31, 34, 52, 58], [20, 23, 32, 35, 53, 59]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17604⟩⟩, [21, 33], [22, 23, 34, 35]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 11⟩], ⟨8976, 0⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [24, 25, 26], [27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 11⟩], ⟨8976, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 9240⟩⟩, [27, 38, 54], [28, 39, 55]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 17⟩], ⟨0, 23496⟩⟩, [27, 28, 54, 55], [29, 30, 56, 57]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨10764, 0⟩⟩, [27, 28, 29, 30, 31, 32], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨15, 0⟩], ⟨8784, 0⟩⟩, [29, 30, 56, 57], [31, 32, 58, 59]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 11⟩], ⟨5664, 0⟩⟩, [36, 37], [38, 39]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14208⟩⟩, [36, 37], [40, 41]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 32520⟩⟩, [36, 37, 38, 39, 40, 41], [42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨16, 0⟩, ⟨8, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [36, 37, 38, 39, 40, 41], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 35⟩, ⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 39⟩], ⟨0, 73128⟩⟩, [38, 39], [40, 41]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨0, 13⟩], ⟨0, 14472⟩⟩, [42, 43], [46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨13296, 0⟩⟩, [42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩], ⟨4752, 0⟩⟩, [48, 49, 50, 51, 52, 53], [54, 55, 56, 57, 58, 59]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [18, 14, 14, 14, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [14, 14, 14, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [19, 20, 20, 21, 21, 22, 22, 22, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [20, 20, 21, 21, 22, 22, 22, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [23, 24, 24, 22, 22, 22, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [24, 24, 22, 22, 22, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [25, 22, 22, 22, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [22, 22, 22, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [26, 26, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [25, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [27, 27, 28, 28, 28, 28, 28, 28, 3, 3, 3, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [30, 28, 28, 28, 28, 28, 28, 3, 3, 3, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [28, 28, 28, 28, 28, 28, 3, 3, 3, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [31, 32, 32, 3, 3, 33, 33, 33, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [32, 32, 3, 3, 33, 33, 33, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [3, 34, 34, 33, 33, 33, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [34, 34, 33, 33, 33, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [25, 33, 33, 33, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [33, 33, 33, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [26, 26, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [19, 35, 35, 36, 36, 37, 37, 37, 37, 37, 37, 3, 3, 3, 3, 3, 3, 38, 38, 38, 38, 38, 38], [35, 35, 36, 36, 37, 37, 37, 37, 37, 37, 3, 3, 3, 3, 3, 3, 38, 38, 38, 38, 38, 38], [31, 39, 39, 37, 37, 37, 37, 37, 37, 3, 3, 3, 3, 3, 3, 38, 38, 38, 38, 38, 38], [39, 39, 37, 37, 37, 37, 37, 37, 3, 3, 3, 3, 3, 3, 38, 38, 38, 38, 38, 38], [7, 37, 37, 37, 37, 37, 37, 3, 3, 3, 3, 3, 3, 38, 38, 38, 38, 38, 38], [37, 37, 37, 37, 37, 37, 3, 3, 3, 3, 3, 3, 38, 38, 38, 38, 38, 38], [7, 3, 3, 40, 40, 41, 41, 41, 41, 41, 41, 24, 24, 24, 24, 24, 24], [3, 3, 40, 40, 41, 41, 41, 41, 41, 41, 24, 24, 24, 24, 24, 24], [23, 7, 7, 41, 41, 41, 41, 41, 41, 24, 24, 24, 24, 24, 24], [7, 7, 41, 41, 41, 41, 41, 41, 24, 24, 24, 24, 24, 24], [3, 41, 41, 41, 41, 41, 41, 24, 24, 24, 24, 24, 24], [41, 41, 41, 41, 41, 41, 24, 24, 24, 24, 24, 24], [19, 20, 20, 21, 21, 42, 42, 42, 42, 42, 42], [20, 20, 21, 21, 42, 42, 42, 42, 42, 42], [23, 24, 24, 42, 42, 42, 42, 42, 42], [24, 24, 42, 42, 42, 42, 42, 42], [25, 42, 42, 42, 42, 42, 42], [42, 42, 42, 42, 42, 42], [31, 32, 32, 3, 3], [32, 32, 3, 3], [3, 34, 34], [34, 34], [25], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0380 w150MassD6Chunk0380_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0381 w150MassD6Chunk0381_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0381 w150MassD6Chunk0381_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0381 w150MassD6Chunk0381_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0381 w150MassD6Chunk0381_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0381 w150MassD6Chunk0381_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0381 w150MassD6Chunk0381_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0381 w150MassD6Chunk0381_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0381 w150MassD6Chunk0381_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0381 w150MassD6Chunk0381_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0381 w150MassD6Chunk0381_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0381 w150MassD6Chunk0381_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0382 w150MassD6Chunk0382_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0382 w150MassD6Chunk0382_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0382 w150MassD6Chunk0382_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0382 w150MassD6Chunk0382_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0382 w150MassD6Chunk0382_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0382 w150MassD6Chunk0382_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0382 w150MassD6Chunk0382_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0382 w150MassD6Chunk0382_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0382 w150MassD6Chunk0382_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0382 w150MassD6Chunk0382_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0382 w150MassD6Chunk0382_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0383 w150MassD6Chunk0383_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0383 w150MassD6Chunk0383_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0383 w150MassD6Chunk0383_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0383 w150MassD6Chunk0383_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0383 w150MassD6Chunk0383_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0383 w150MassD6Chunk0383_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0383 w150MassD6Chunk0383_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0383 w150MassD6Chunk0383_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0383 w150MassD6Chunk0383_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0383 w150MassD6Chunk0383_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0383 w150MassD6Chunk0383_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0384 w150MassD6Chunk0384_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0384 w150MassD6Chunk0384_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0384 w150MassD6Chunk0384_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0384 w150MassD6Chunk0384_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0384 w150MassD6Chunk0384_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0384 w150MassD6Chunk0384_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0384 w150MassD6Chunk0384_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0384 w150MassD6Chunk0384_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0384 w150MassD6Chunk0384_checked ⟨8, by decide⟩],
    161390602950985728260060282036149901347981691429725775129889775453425804891196805885234942411434506570777839967737479168⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0251Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7894, 8110, 8542, 10394, 10656, 12004], 16⟩, [⟨![498, 498, 498, 660, 660, 786], 1⟩, ⟨![494, 494, 494, 660, 672, 786], 1⟩, ⟨![524, 524, 524, 660, 672, 696], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![524, 524, 524, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 13, 8, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 14, 3, 4, 5], ![0, 9, 14, 11, 4, 5], ![0, 9, 14, 11, 12, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 14, 11, 4, 5], ![0, 15, 14, 11, 12, 5]], [
      ⟨⟨![⟨0, 58⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 45⟩, ⟨0, 28⟩], ⟨0, 90012⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 5616⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 58⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 78792⟩⟩, [1, 10], [2, 3, 11, 12]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 39396⟩⟩, [2, 4, 11], [3, 5, 12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 4272⟩⟩, [4, 5, 8], [6, 7, 9]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14208⟩⟩, [4, 5], [8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨14208, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨22, 0⟩, ⟨39, 0⟩], ⟨73128, 0⟩⟩, [4, 5, 6, 7, 8, 9], [13, 14, 15]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨28116, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 4620⟩⟩, [6, 14, 18], [7, 15, 19]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨4, 0⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 39⟩], ⟨0, 73128⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 11⟩], ⟨5664, 0⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 9240⟩⟩, [13, 17], [14, 15, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 14⟩], ⟨0, 11220⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9], [5, 5, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9], [10, 11, 11, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9], [11, 11, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9], [5, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 9, 9, 9, 9], [3, 3, 12, 12, 12, 9, 9, 9, 9], [4, 12, 12, 12, 9, 9, 9, 9], [12, 12, 12, 9, 9, 9, 9], [13, 13, 9, 9, 9, 9], [10, 9, 9, 9, 9], [9, 9, 9, 9], [14, 14, 14], [13, 13], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0384 w150MassD6Chunk0384_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901347981691429725775129889775453425804890483182038881962629361688614581767586634006528⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_misc : w150D6Packet0251Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_vertices01 : sliceAll w150D6Packet0251Packet.geometry.vertices (fastVertexTest w150D6Packet0251Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_vertices02 : sliceAll w150D6Packet0251Packet.geometry.vertices (fastVertexTest w150D6Packet0251Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_vertices03 : sliceAll w150D6Packet0251Packet.geometry.vertices (fastVertexTest w150D6Packet0251Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_vertices04 : sliceAll w150D6Packet0251Packet.geometry.vertices (fastVertexTest w150D6Packet0251Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_vertices_all : sliceLedger w150D6Packet0251Packet.geometry.vertices (fastVertexTest w150D6Packet0251Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0251_vertices01, w150D6Packet0251_vertices02, w150D6Packet0251_vertices03, w150D6Packet0251_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_vertices_all_standard : sliceLedger w150D6Packet0251Packet.geometry.vertices (w150D6Packet0251Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0251_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_planes01 : sliceAll w150D6Packet0251Packet.geometry.planes (fun G => G.check w150D6Packet0251Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_planes02 : sliceAll w150D6Packet0251Packet.geometry.planes (fun G => G.check w150D6Packet0251Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_planes03 : sliceAll w150D6Packet0251Packet.geometry.planes (fun G => G.check w150D6Packet0251Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_planes04 : sliceAll w150D6Packet0251Packet.geometry.planes (fun G => G.check w150D6Packet0251Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_planes05 : sliceAll w150D6Packet0251Packet.geometry.planes (fun G => G.check w150D6Packet0251Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_planes_all : sliceLedger w150D6Packet0251Packet.geometry.planes (fun G => G.check w150D6Packet0251Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0251_planes01, w150D6Packet0251_planes02, w150D6Packet0251_planes03, w150D6Packet0251_planes04, w150D6Packet0251_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_pairs01 : sliceAll (List.range w150D6Packet0251Packet.geometry.faces.length) w150D6Packet0251Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_pairs02 : sliceAll (List.range w150D6Packet0251Packet.geometry.faces.length) w150D6Packet0251Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_pairs03 : sliceAll (List.range w150D6Packet0251Packet.geometry.faces.length) w150D6Packet0251Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_pairs04 : sliceAll (List.range w150D6Packet0251Packet.geometry.faces.length) w150D6Packet0251Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_pairs05 : sliceAll (List.range w150D6Packet0251Packet.geometry.faces.length) w150D6Packet0251Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_pairs_all : sliceLedger (List.range w150D6Packet0251Packet.geometry.faces.length) w150D6Packet0251Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0251_pairs01, w150D6Packet0251_pairs02, w150D6Packet0251_pairs03, w150D6Packet0251_pairs04, w150D6Packet0251_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_volumes01 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_volumes02 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_volumes03 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_volumes04 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_volumes05 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_volumes06 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_volumes07 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_volumes_all : sliceLedger (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0251_volumes01, w150D6Packet0251_volumes02, w150D6Packet0251_volumes03, w150D6Packet0251_volumes04, w150D6Packet0251_volumes05, w150D6Packet0251_volumes06, w150D6Packet0251_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0251 : List (ChamberPacket 5) := [w150D6Packet0251Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_checked : w150D6Packet0251.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0251_misc w150D6Packet0251_vertices_all_standard w150D6Packet0251_planes_all w150D6Packet0251_pairs_all w150D6Packet0251_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0251_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0251) 32651735040000000000000 735751317600 = true := by decide +kernel

end Goldbach.DS7.Finite

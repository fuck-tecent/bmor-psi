import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data016
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data017

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data031 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0153 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9912, 11224, 12136, 15224, 16304], 18⟩, [⟨![621, 621, 672, 786, 900], 1⟩, ⟨![564, 564, 676, 896, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![619, 619, 676, 786, 900], 1⟩, ⟨![613, 613, 676, 786, 912], 1⟩, ⟨![615, 615, 672, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 3, 4], ![0, 2, 3, 7, 4], ![0, 2, 3, 8, 7], ![0, 2, 7, 4, 5], ![0, 2, 7, 9, 5], ![0, 2, 8, 7, 9], ![0, 2, 8, 10, 9], ![0, 11, 6, 3, 4], ![0, 11, 3, 7, 4], ![0, 11, 3, 8, 7], ![0, 11, 12, 6, 4], ![0, 11, 12, 7, 4], ![0, 11, 12, 13, 7], ![0, 11, 14, 8, 7], ![0, 11, 14, 13, 7], ![0, 15, 1, 4, 5], ![0, 15, 1, 6, 4], ![0, 15, 7, 4, 5], ![0, 15, 7, 9, 5], ![0, 15, 12, 6, 4], ![0, 15, 12, 7, 4], ![0, 15, 12, 13, 7], ![0, 15, 16, 7, 9], ![0, 15, 16, 13, 7], ![0, 17, 8, 7, 9], ![0, 17, 8, 10, 9], ![0, 17, 14, 8, 7], ![0, 17, 14, 13, 7], ![0, 17, 16, 7, 9], ![0, 17, 16, 13, 7]], [
      ⟨⟨![⟨0, 48⟩, ⟨0, 50⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 132300⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨912, 0⟩, ⟨950, 0⟩, ⟨1811, 0⟩, ⟨899, 0⟩], ⟨3079908, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨38, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨4644, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨35388, 0⟩⟩, [0, 1, 2, 9], [12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 54216⟩⟩, [0, 1, 2, 9], [15, 16, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [3, 5, 6, 10, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25], [4, 7, 8, 11, 15, 16, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨32928, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 16⟩], ⟨0, 42528⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨51, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨48480, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩], ⟨42132, 0⟩⟩, [3, 4, 5, 6, 7, 8, 10, 11], [12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [3, 4, 5, 6, 7, 8, 10, 11, 13, 19, 20, 22], [14, 15, 16, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 49⟩], ⟨0, 165228⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 64⟩, ⟨0, 16⟩], ⟨0, 75456⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨23724, 0⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 37584⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 57⟩], ⟨0, 150072⟩⟩, [12, 17, 18, 21], [13, 19, 20, 22]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 61⟩], ⟨0, 153216⟩⟩, [12, 17, 18, 21], [14, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 2⟩], ⟨32700, 0⟩⟩, [15, 26, 27, 28], [16, 29, 30, 31]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨50, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨132300, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨55, 0⟩, ⟨0, 41⟩], ⟨73044, 0⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 2581⟩, ⟨0, 2809⟩, ⟨0, 2695⟩, ⟨0, 2793⟩], ⟨0, 7353528⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨155, 0⟩, ⟨98, 0⟩, ⟨0, 0⟩], ⟨187572, 0⟩⟩, [19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 53⟩, ⟨0, 47⟩, ⟨0, 41⟩], ⟨0, 122184⟩⟩, [21, 22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 98⟩], ⟨0, 77028⟩⟩, [24, 30], [25, 31]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 816⟩, ⟨32, 0⟩], ⟨0, 523200⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 36576⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [28, 29], [30, 31]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [13, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [2, 2, 4, 4, 4, 5, 5, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [6, 10, 10, 10, 11, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [10, 10, 10, 11, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [16, 17, 6, 6, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [11, 6, 6, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [6, 6, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [18, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [19, 16, 16, 20, 20, 20, 17, 17, 6, 6, 6, 6, 6, 6], [16, 16, 20, 20, 20, 17, 17, 6, 6, 6, 6, 6, 6], [21, 22, 22, 22, 11, 11, 6, 6, 6, 6, 6, 6], [22, 22, 22, 11, 11, 6, 6, 6, 6, 6, 6], [16, 17, 23, 23, 6, 6, 6, 6, 6, 6], [11, 23, 23, 6, 6, 6, 6, 6, 6], [23, 23, 6, 6, 6, 6, 6, 6], [24, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [25, 26, 26, 18, 18], [26, 26, 18, 18], [18, 27, 27], [27, 27], [24], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨19, by decide⟩],
    14134775254479527535715651037126604562756518778208297360997372477778690048⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0153_fast : w150D5Packet0153.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0153_checked : w150D5Packet0153.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0153_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0153_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0153) 96745881600000000 208339968 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0154 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6144, 7328, 8088, 10736, 10904], 12⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 7], ![0, 1, 3, 4, 7], ![0, 1, 5, 3, 6], ![0, 1, 5, 8, 6], ![0, 9, 3, 6, 7], ![0, 9, 3, 4, 7], ![0, 9, 10, 6, 7], ![0, 11, 10, 6, 7], ![0, 11, 1, 6, 7], ![0, 11, 1, 8, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 2, 3, 10], [1, 4, 5, 11]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 9⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨1164, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 22164⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨36, 0⟩, ⟨83, 0⟩, ⟨49, 0⟩], ⟨138228, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 65⟩, ⟨0, 16⟩], ⟨0, 77256⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨134352, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34476⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 0, 0, 3, 3, 3, 4, 4, 4], [0, 0, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 8, 9, 9, 9], [8, 9, 9, 9], [9, 9, 9], [10, 10], [0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨3, by decide⟩],
    14134775254479527535715651037126604562756518788111817675280414676938129408⟩,
  ⟨⟨⟨![4116, 4892, 5400, 7184, 7208], 8⟩, [⟨![564, 564, 676, 896, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![562, 562, 676, 900, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 4, 7]], [
      ⟨⟨![⟨0, 24⟩, ⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 0⟩], ⟨0, 43860⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 50⟩, ⟨0, 97⟩, ⟨0, 49⟩], ⟨0, 164748⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 50⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 132300⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨7, by decide⟩],
    14134775254479527535715651037126604562756518778208278471531458591383879680⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0154_fast : w150D5Packet0154.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0154_checked : w150D5Packet0154.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0154_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0154_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0154) 96745881600000000 12103680 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0155 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6126, 7322, 8096, 10784, 10872], 12⟩, [⟨![456, 660, 676, 900, 908], 1⟩, ⟨![562, 562, 676, 900, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 5, 3], ![0, 7, 1, 2, 4], ![0, 7, 8, 2, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 2, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨98, 0⟩], ⟨180000, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨147, 0⟩, ⟨98, 0⟩], ⟨244896, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 91800⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4944⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 80172⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [4, 6, 7, 10], [5, 8, 9, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨23988, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨0, 3876⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨45696, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [3, 3, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 5, 5, 7, 7], [5, 5, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨19, by decide⟩],
    14134775254479527535715651037126604562756518788111798785814500790543319040⟩,
  ⟨⟨⟨![5070, 5682, 6740, 8776, 9732], 10⟩, [⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 6, 7, 8, 3], ![0, 6, 7, 3, 4], ![0, 6, 2, 3, 4], ![0, 6, 2, 4, 5], ![0, 6, 9, 8, 3], ![0, 6, 9, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 31332⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29100, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨39444, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29100, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 29100⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34272, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 3, 3, 4, 4], [3, 3, 4, 4], [5, 6, 6], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨27, by decide⟩],
    14134775254479527535715651037126430338187251416047791841295674859778473984⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0155_fast : w150D5Packet0155.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0155_checked : w150D5Packet0155.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0155_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0155_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0155) 96745881600000000 615541248 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0156 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5927, 6837, 8096, 10784, 11556], 12⟩, [⟨![456, 656, 676, 900, 912], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 4, 6], ![0, 1, 5, 6, 7], ![0, 1, 8, 3, 4], ![0, 1, 8, 4, 6], ![0, 9, 1, 2, 5], ![0, 9, 1, 5, 7], ![0, 9, 10, 1, 7], ![0, 11, 1, 8, 6], ![0, 11, 1, 6, 7], ![0, 11, 10, 1, 7]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨50, 0⟩, ⟨0, 1⟩], ⟨32700, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29100, 0⟩⟩, [0, 1, 4, 6], [2, 3, 5, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨50, 0⟩, ⟨50, 0⟩], ⟨78600, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨75000, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨149, 0⟩, ⟨98, 0⟩], ⟨186300, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 36300⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 151⟩, ⟨0, 49⟩, ⟨0, 100⟩, ⟨0, 100⟩], ⟨0, 258600⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨36300, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨82200, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [1, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [1, 4, 7, 7, 7], [4, 7, 7, 7], [7, 7, 7], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨9, by decide⟩],
    14134775254479527535715651037126430338187251416047772951829760973383663616⟩,
  ⟨⟨⟨![3852, 4872, 5392, 6776, 7908], 8⟩, [⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 3], ![0, 5, 6, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 30420⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 28188⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33360, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨13, by decide⟩],
    14134775254479527535715651037126430338187251416047792136442454139224457216⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0156_fast : w150D5Packet0156.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0156_checked : w150D5Packet0156.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0156_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0156_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0156) 96745881600000000 443146752 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0157 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6684, 7256, 8088, 9850, 11322], 12⟩, [⟨![615, 615, 672, 786, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![613, 613, 676, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 38304⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨15, 0⟩, ⟨0, 19⟩, ⟨0, 34⟩], ⟨0, 41952⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 38304⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 102⟩], ⟨0, 87780⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 4⟩], ⟨0, 38532⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 51⟩], ⟨0, 43890⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 34⟩], ⟨0, 41952⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 4⟩], ⟨0, 38532⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 114⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 1, 1, 7, 7], [1, 1, 7, 7], [6, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨25, by decide⟩],
    14134775254479527535715651037126430338184655257715004113198367412454424576⟩,
  ⟨⟨⟨![6328, 7124, 8088, 10318, 11342], 12⟩, [⟨![558, 558, 672, 900, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 38304⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 34656⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 38304⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 65436⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 53⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 65436⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 34656⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 1, 1, 7, 7], [1, 1, 7, 7], [6, 8, 8], [8, 8], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨7, by decide⟩],
    14134775254479527535715651037126430338184655267618524427481409611613863936⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0157_fast : w150D5Packet0157.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0157_checked : w150D5Packet0157.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0157_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0157_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0157) 96745881600000000 665428992 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0158 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6378, 7358, 8088, 9646, 11730], 12⟩, [⟨![570, 660, 672, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨51, 0⟩], ⟨0, 15648⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 0⟩], ⟨0, 38076⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨39834, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 1800⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨7476, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨114, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 34020⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 34248⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 37896⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 1, 1], [7, 7, 1, 1], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨19, by decide⟩],
    14134775254479527535715651037126430338184655257715004408345146691900407808⟩,
  ⟨⟨⟨![7046, 8658, 9436, 11482, 13778], 14⟩, [⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 11, 5, 4], ![0, 9, 11, 10, 4], ![0, 12, 6, 3, 4], ![0, 12, 6, 7, 4], ![0, 12, 10, 3, 4], ![0, 13, 8, 5, 4], ![0, 13, 8, 7, 4], ![0, 13, 11, 5, 4], ![0, 13, 11, 10, 4], ![0, 13, 12, 7, 4], ![0, 13, 12, 10, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨128034, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 2⟩], ⟨0, 38076⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 30420⟩⟩, [0, 1, 6, 7, 8, 9, 10], [4, 5, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 11, 12, 14, 15, 18], [6, 7, 8, 9, 10, 13, 16, 17, 19]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3, 4, 5], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 26544⟩⟩, [0, 1, 2, 3, 4, 5], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1914, 0⟩⟩, [2, 11], [3, 12]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨34, 0⟩, ⟨49, 0⟩, ⟨32, 0⟩], ⟨95496, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 34248⟩⟩, [4, 14], [5, 15]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 65436⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 49212⟩⟩, [6, 7], [9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [6, 7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [8, 11, 12, 13], [9, 10, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [9, 16], [10, 17]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 30600⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34476⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 9, 10, 10, 11, 11, 11, 2, 2, 2, 2, 2, 2], [9, 10, 10, 11, 11, 11, 2, 2, 2, 2, 2, 2], [12, 12, 11, 11, 11, 2, 2, 2, 2, 2, 2], [13, 11, 11, 11, 2, 2, 2, 2, 2, 2], [11, 11, 11, 2, 2, 2, 2, 2, 2], [6, 3, 12, 12, 12, 12, 12, 12], [3, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12], [8, 3, 3, 14, 14], [3, 3, 14, 14], [13, 15, 15], [15, 15], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨9, by decide⟩],
    14134775254479527535715651037126430338184655267618524722628188891059847168⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0158_fast : w150D5Packet0158.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0158_checked : w150D5Packet0158.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0158_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0158_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0158) 96745881600000000 526958592 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0159 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4504, 4524, 5392, 6298, 8082], 8⟩, [⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 3828⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨114, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨13, by decide⟩],
    14134775254479527535715651037126430338184655257715004426773876367100477440⟩,
  ⟨⟨⟨![4484, 4504, 5392, 6318, 8102], 8⟩, [⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨3828, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1914, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨17, by decide⟩],
    14134775254479527535715651037126430338184655267618524741056918566259916800⟩,
  ⟨⟨⟨![3954, 4158, 5392, 6980, 8316], 8⟩, [⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 31332⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 39444⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 39444⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨21, by decide⟩],
    14134775254479527535715651037126343225901319655801145217396172327116341248⟩,
  ⟨⟨⟨![4255, 4557, 6072, 8088, 9428], 9⟩, [⟨![456, 456, 676, 900, 1112], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 2], ![0, 1, 5, 2, 3], ![0, 7, 1, 3, 4], ![0, 7, 1, 5, 3], ![0, 7, 8, 1, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 36300⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨82200, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨36300, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨82200, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨27, by decide⟩],
    14134775254479527535715651037126343225901319655801126327930258440721530880⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0159_fast : w150D5Packet0159.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0159_checked : w150D5Packet0159.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0159_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0159_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0159) 96745881600000000 215626752 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0160 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6772, 8056, 9436, 11492, 14644], 14⟩, [⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 7, 3, 4, 6], ![0, 7, 8, 4, 6], ![0, 7, 9, 3, 4], ![0, 7, 9, 10, 4], ![0, 11, 1, 5, 4], ![0, 11, 1, 4, 6], ![0, 11, 8, 4, 6], ![0, 12, 2, 3, 4], ![0, 12, 2, 5, 4], ![0, 12, 9, 3, 4], ![0, 12, 9, 10, 4], ![0, 12, 13, 5, 4], ![0, 12, 13, 10, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 33360⟩⟩, [0, 10], [1, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨38, 0⟩, ⟨1003, 0⟩, ⟨34, 0⟩], ⟨723996, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨34476, 0⟩⟩, [0, 1, 2, 10, 11], [3, 4, 5, 6, 12, 13]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨45078, 0⟩⟩, [0, 1, 2], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 68952⟩⟩, [0, 1, 2], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨99642, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 137904⟩⟩, [3], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨558, 0⟩⟩, [3, 4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [3, 4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 95178⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 38262⟩⟩, [5, 12], [6, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33360, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35592, 0⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 42846⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 23874⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 32244⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨558, 0⟩⟩, [14], [15]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 9, 7, 7, 7, 8, 8, 8, 8, 8, 8], [10, 7, 7, 7, 8, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8, 8], [11, 12, 13, 13, 13, 13, 13, 13], [12, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [0, 2, 2, 14, 14], [2, 2, 14, 14], [10, 15, 15], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨9, by decide⟩],
    14134775254479527535715651037126343225901319655801145512542951606562324480⟩,
  ⟨⟨⟨![6176, 6440, 8088, 9676, 12820], 12⟩, [⟨![513, 513, 672, 786, 1116], 1⟩, ⟨![511, 511, 676, 786, 1116], 1⟩, ⟨![558, 558, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 3], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 5, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 55⟩, ⟨39, 0⟩, ⟨0, 8⟩, ⟨94, 0⟩], ⟨60300, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 28188⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 53⟩, ⟨4, 0⟩], ⟨0, 30420⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨30150, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨2, 0⟩], ⟨0, 1116⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨11, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩], ⟨39636, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 212⟩, ⟨2695, 0⟩, ⟨0, 110⟩], ⟨1611720, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 29304⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 53⟩, ⟨2, 0⟩], ⟨0, 31992⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨11, 0⟩, ⟨30, 0⟩, ⟨0, 4⟩], ⟨12912, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨2, 0⟩], ⟨0, 26616⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9], [8, 8, 9, 9], [6, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨21, by decide⟩],
    14134775254479527535715651037126343225901319655801145530971681281762394112⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0160_fast : w150D5Packet0160.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0160_checked : w150D5Packet0160.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0160_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0160_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0160) 96745881600000000 1192387584 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0161 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6084, 7348, 8088, 9472, 12208], 12⟩, [⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 4], ![0, 7, 8, 9, 2], ![0, 10, 1, 2, 4], ![0, 10, 1, 6, 4], ![0, 10, 11, 1, 2], ![0, 10, 11, 9, 2], ![0, 10, 8, 2, 4], ![0, 10, 8, 9, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 17⟩], ⟨0, 46266⟩⟩, [0, 6], [1, 2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨34476, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 12684⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 3930⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 78816⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨42726, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨26106, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35592, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨558, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 1, 1], [7, 7, 1, 1], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨3, by decide⟩],
    14134775254479527535715651037126343225898723507371878098728686358397714432⟩,
  ⟨⟨⟨![5570, 5630, 6740, 7880, 10180], 10⟩, [⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 558, 676, 786, 1022], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 4], ![0, 9, 8, 2, 4], ![0, 9, 1, 2, 4], ![0, 9, 1, 6, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 3930⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨2, 0⟩], ⟨0, 1116⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2], [3, 1, 1, 2, 2, 2], [1, 1, 2, 2, 2], [2, 4, 4, 4], [4, 4, 4], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨11, by decide⟩],
    14134775254479527535715651037126343225898723507371878117157416033597784064⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0161_fast : w150D5Packet0161.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0161_checked : w150D5Packet0161.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0161_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0161_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0161) 96745881600000000 11707392 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0162 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5686, 6114, 8088, 9860, 13452], 12⟩, [⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 672, 888, 1128], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![456, 456, 676, 888, 1124], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![511, 511, 676, 786, 1116], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![513, 513, 672, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 7, 5, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨32448, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨32448, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨165, 0⟩, ⟨55, 0⟩], ⟨210540, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 57⟩, ⟨0, 2⟩], ⟨0, 40104⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨130332, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 57⟩, ⟨0, 2⟩], ⟨0, 40104⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨23, by decide⟩],
    14134775254479527535715651037126299669758353775677822218445469263127904256⟩,
  ⟨⟨⟨![4255, 4557, 6072, 7376, 10140], 9⟩, [⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![456, 456, 672, 888, 1128], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![456, 456, 676, 888, 1124], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![456, 456, 676, 884, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 3, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 36048⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 88200⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 124248⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 89772⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨29, by decide⟩],
    14134775254479527535715651037126299669758353775677973334172918892751486976⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0162_fast : w150D5Packet0162.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0162_checked : w150D5Packet0162.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0162_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0162_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0162) 96745881600000000 77755392 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0163 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5600, 5856, 8088, 9688, 13968], 12⟩, [⟨![456, 456, 672, 888, 1128], 1⟩, ⟨![456, 456, 672, 816, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![456, 456, 676, 812, 1200], 1⟩, ⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![456, 456, 676, 884, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 7, 5, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨6912, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨6912, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩, ⟨1, 0⟩], ⟨14568, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩], ⟨31368, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨13, 0⟩, ⟨931, 0⟩, ⟨49, 0⟩], ⟨713832, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 36048⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨64968, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨5, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩], ⟨31368, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 36048⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨2, by decide⟩],
    14134775254479527535715651037126277891686870835616311678198043259585953792⟩,
  ⟨⟨⟨![3676, 3732, 5392, 6344, 9656], 8⟩, [⟨![456, 456, 672, 786, 1230], 1⟩, ⟨![456, 456, 676, 786, 1226], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![456, 456, 676, 812, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩, ⟨![456, 456, 672, 816, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩], ⟨0, 5340⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 6912⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 6912⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨6, by decide⟩],
    14134775254479527535715651037126267002651129365585480850210605443003187200⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0163_fast : w150D5Packet0163.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0163_checked : w150D5Packet0163.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0163_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0163_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0163) 96745881600000000 192076800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0164 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7082, 8478, 9440, 12668, 12732], 14⟩, [⟨![456, 648, 672, 912, 912], 1⟩, ⟨![456, 660, 672, 906, 906], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![558, 558, 672, 906, 906], 1⟩, ⟨![558, 558, 676, 904, 904], 1⟩, ⟨![456, 660, 676, 904, 904], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![456, 656, 676, 900, 912], 1⟩, ⟨![552, 552, 672, 912, 912], 1⟩, ⟨![550, 550, 676, 912, 912], 1⟩, ⟨![456, 644, 676, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 4, 6, 7], ![0, 1, 4, 7, 5], ![0, 1, 8, 2, 5], ![0, 1, 8, 7, 5], ![0, 9, 2, 3, 4], ![0, 9, 2, 4, 5], ![0, 9, 10, 2, 3], ![0, 11, 4, 6, 7], ![0, 11, 4, 7, 5], ![0, 11, 9, 4, 5], ![0, 11, 12, 7, 5], ![0, 11, 12, 9, 5], ![0, 13, 8, 2, 5], ![0, 13, 8, 7, 5], ![0, 13, 12, 7, 5], ![0, 13, 12, 9, 5], ![0, 13, 9, 2, 5], ![0, 13, 9, 10, 2]], [
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨51, 0⟩, ⟨34, 0⟩], ⟨84960, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨50688, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4944, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2016⟩⟩, [0, 1, 2, 3, 4, 5, 9, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨912, 0⟩⟩, [0, 1, 2, 3, 4, 5, 9, 10], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨34, 0⟩, ⟨0, 34⟩], ⟨0, 27840⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33360, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨185424, 0⟩⟩, [4, 14], [5, 15]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨50, 0⟩, ⟨51, 0⟩, ⟨67, 0⟩], ⟨151488, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 25⟩], ⟨0, 50856⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨14400, 0⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [6, 7, 8, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1344⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ⟨32448, 0⟩⟩, [9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8976⟩⟩, [12, 14, 15, 16], [13, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 86928⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 47⟩], ⟨0, 40272⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨0, 75⟩, ⟨0, 75⟩, ⟨0, 100⟩], ⟨0, 225768⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [13, 3, 5, 5, 14, 14, 14, 14, 14, 14], [3, 5, 5, 14, 14, 14, 14, 14, 14], [12, 12, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [8, 16, 16, 15, 15], [16, 16, 15, 15], [15, 17, 17], [17, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨26, by decide⟩],
    14134775254479527535715639345113505915535769307062404469364608791247585280⟩,
  ⟨⟨⟨![6114, 7318, 8088, 10820, 10860], 12⟩, [⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 660, 676, 904, 904], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 660, 672, 906, 906], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![562, 562, 676, 900, 900], 1⟩, ⟨![558, 558, 676, 904, 904], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 906, 906], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 4, 6], ![0, 7, 3, 8, 9], ![0, 7, 3, 4, 9], ![0, 7, 2, 3, 4], ![0, 5, 10, 8, 9], ![0, 5, 10, 11, 8], ![0, 5, 3, 8, 9], ![0, 5, 3, 4, 9], ![0, 5, 4, 6, 10], ![0, 5, 4, 10, 9]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨24, 0⟩, ⟨0, 0⟩], ⟨15564, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 9588⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4944⟩⟩, [1, 8, 9], [2, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 45900⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨91800, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 34⟩, ⟨34, 0⟩], ⟨7752, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨53448, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 30600⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 15⟩, ⟨0, 51⟩, ⟨0, 102⟩], ⟨0, 145248⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩, ⟨34, 0⟩], ⟨64872, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [6, 7, 7, 8, 8], [7, 7, 8, 8], [9, 3, 3], [3, 3], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨7, by decide⟩],
    14134775254479527535715639345113505915533173158633137055550343543082975232⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0164_fast : w150D5Packet0164.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0164_checked : w150D5Packet0164.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0164_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0164_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0164) 96745881600000000 16555008 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0165 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7876, 9036, 10784, 14496, 15408], 16⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩, ⟨![552, 552, 672, 912, 912], 1⟩, ⟨![550, 550, 676, 912, 912], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![456, 648, 672, 912, 912], 1⟩, ⟨![456, 644, 676, 912, 912], 1⟩, ⟨![456, 656, 676, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 5, 8, 7], ![0, 1, 5, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 5, 4], ![0, 9, 10, 11, 5], ![0, 9, 12, 2, 5], ![0, 9, 12, 11, 5], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 14, 7, 4], ![0, 13, 14, 10, 4], ![0, 13, 9, 3, 4], ![0, 13, 9, 10, 4], ![0, 14, 5, 8, 7], ![0, 14, 5, 7, 4], ![0, 14, 10, 5, 4], ![0, 14, 10, 11, 5], ![0, 14, 11, 5, 8], ![0, 14, 11, 15, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨1116, 0⟩⟩, [0, 2, 3, 12, 13, 14, 15, 16, 17], [1, 4, 5, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨10332, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29304, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨20676, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨39648, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 16], [8, 9, 11, 14, 15, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨27072, 0⟩⟩, [2, 12], [3, 13]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 147⟩, ⟨49, 0⟩], ⟨0, 49212⟩⟩, [4, 18], [5, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨53, 0⟩, ⟨0, 15⟩], ⟨24144, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10128⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨15504, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 17⟩], ⟨0, 49776⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩], ⟨67248, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨145, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨162096, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩, ⟨0, 1⟩], ⟨0, 33360⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨145, 0⟩, ⟨43, 0⟩, ⟨0, 110⟩, ⟨94, 0⟩], ⟨105180, 0⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨0, 15⟩], ⟨24348, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨153, 0⟩, ⟨0, 47⟩], ⟨61128, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨50, 0⟩, ⟨1325, 0⟩, ⟨0, 375⟩], ⟨585444, 0⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 5, 5, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [5, 5, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 12, 12, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 12, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [5, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [6, 5, 5, 13, 13, 0, 0, 0, 0, 0, 0], [5, 5, 13, 13, 0, 0, 0, 0, 0, 0], [14, 15, 15, 0, 0, 0, 0, 0, 0], [15, 15, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [7, 16, 16, 17, 17], [16, 16, 17, 17], [17, 18, 18], [18, 18], [19], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨3, by decide⟩],
    14134775254479527535715639345113331690963905786569111221565603725923319808⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0165_fast : w150D5Packet0165.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0165_checked : w150D5Packet0165.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0165_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0165_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0165) 96745881600000000 204456960 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0166 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5660, 6036, 8088, 10872, 12544], 12⟩, [⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![456, 456, 676, 900, 1112], 1⟩, ⟨![456, 456, 676, 912, 1100], 1⟩, ⟨![456, 456, 672, 912, 1104], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 2, 4], ![0, 1, 8, 7, 4], ![0, 9, 10, 3, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 11, 10, 3, 4], ![0, 11, 6, 3, 4], ![0, 11, 6, 7, 4]], [
      ⟨⟨![⟨0, 12⟩, ⟨0, 0⟩, ⟨147, 0⟩, ⟨0, 49⟩], ⟨49212, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [0, 1, 4, 6, 7, 8], [2, 3, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 29304⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29304, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨10332, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 27072⟩⟩, [2, 10], [3, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10332⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 33228⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 38700⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 27072⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [1, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 7, 1, 1, 1], [8, 1, 1, 1], [1, 1, 1], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨15, by decide⟩],
    14134775254479527535715639345113244578677974026322464597666101193261187072⟩,
  ⟨⟨⟨![5750, 6306, 8088, 11310, 11746], 12⟩, [⟨![456, 456, 672, 1008, 1008], 1⟩, ⟨![456, 456, 672, 1002, 1014], 1⟩, ⟨![456, 456, 676, 998, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩, ⟨![456, 456, 676, 1006, 1006], 1⟩, ⟨![456, 644, 676, 912, 912], 1⟩, ⟨![550, 550, 676, 912, 912], 1⟩, ⟨![456, 648, 672, 912, 912], 1⟩, ⟨![552, 552, 672, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 5, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 6, 4], ![0, 10, 5, 3, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 27072⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩], ⟨7200, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩], ⟨40464, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨27072, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨43, 0⟩, ⟨86, 0⟩], ⟨201312, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 24⟩, ⟨0, 1⟩], ⟨0, 17136⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨145, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨86, 0⟩], ⟨201312, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩, ⟨30, 0⟩], ⟨80928, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨4, 0⟩], ⟨41472, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨48, 0⟩, ⟨2, 0⟩], ⟨34272, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 8, 8], [7, 7, 8, 8], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨27, by decide⟩],
    14134775254479527535715633499106782367352232971829780356433525102193147904⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0166_fast : w150D5Packet0166.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0166_checked : w150D5Packet0166.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0166_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0166_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0166) 96745881600000000 588793344 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0167 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3736, 3912, 5392, 7472, 8288], 8⟩, [⟨![456, 456, 672, 912, 1104], 1⟩, ⟨![456, 456, 676, 912, 1100], 1⟩, ⟨![456, 456, 676, 998, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 456, 672, 1002, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩], ⟨0, 25248⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 27072⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 27072⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨3, by decide⟩],
    14134775254479527535715633499106695255066301211583133732534022569531015168⟩,
  ⟨⟨⟨![3183, 3261, 3787, 3865, 3904], 5⟩, [⟨![660, 660, 760, 760, 760], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![660, 660, 747, 747, 786], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨4, by decide⟩],
    14134775254479525966440240574483656245687035353256940567725613632830046208⟩,
  ⟨⟨⟨![3183, 3261, 3735, 3813, 4008], 5⟩, [⟨![660, 660, 747, 747, 786], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨5, by decide⟩],
    14134775254479525966440240574482959347399581271283767576529593371532984320⟩,
  ⟨⟨⟨![5046, 5202, 5692, 6132, 6728], 8⟩, [⟨![660, 660, 676, 786, 818], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![621, 621, 676, 786, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 16⟩], ⟨0, 111540⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 98964⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 26364⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨9, by decide⟩],
    14134775254479525966440240574482959347399581276235527733671114471062372352⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0167_fast : w150D5Packet0167.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0167_checked : w150D5Packet0167.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0167_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0167_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0167) 96745881600000000 2044303872 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0168 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7275, 7705, 8598, 9098, 10524], 12⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![621, 621, 676, 786, 896], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![619, 619, 676, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![660, 660, 690, 690, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 3, 6, 5], ![0, 7, 1, 2, 5], ![0, 7, 1, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 10, 2, 5], ![0, 7, 10, 9, 5], ![0, 11, 1, 2, 4], ![0, 11, 7, 1, 2], ![0, 11, 7, 10, 2]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 98964⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 98964⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 81576⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨1, 0⟩, ⟨0, 8⟩], ⟨0, 14196⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨2255, 0⟩, ⟨0, 2255⟩, ⟨0, 1599⟩, ⟨2145, 0⟩], ⟨429156, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 2255⟩, ⟨0, 2255⟩, ⟨0, 2337⟩, ⟨0, 2145⟩], ⟨0, 6066492⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 656⟩, ⟨123, 0⟩, ⟨0, 0⟩, ⟨0, 624⟩], ⟨0, 791076⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 55⟩], ⟨0, 11004⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 37⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 105300⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ⟨68748, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 60180⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 35100⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨21, by decide⟩],
    14134775254479525966440240574482959347399581276235603291534835987339280384⟩,
  ⟨⟨⟨![7062, 7634, 8574, 9058, 10872], 12⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![613, 613, 676, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![619, 619, 676, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![660, 660, 690, 690, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 6], ![0, 1, 2, 6, 3], ![0, 7, 1, 3, 4], ![0, 7, 1, 6, 3], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 1, 4], ![0, 7, 10, 9, 4], ![0, 11, 1, 5, 6], ![0, 11, 7, 1, 6], ![0, 11, 7, 10, 1]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨68952, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨47, 0⟩], ⟨114924, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨10, 0⟩, ⟨4, 0⟩], ⟨18816, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 141552⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 36080⟩, ⟨0, 40590⟩, ⟨0, 34153⟩, ⟨0, 43945⟩], ⟨0, 104626908⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2255, 0⟩, ⟨2255, 0⟩, ⟨2009, 0⟩, ⟨2585, 0⟩], ⟨6154524, 0⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨328, 0⟩, ⟨369, 0⟩, ⟨328, 0⟩, ⟨376, 0⟩], ⟨946452, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 55⟩], ⟨0, 11004⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨126900, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ⟨68748, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨44580, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨8, by decide⟩],
    14134775254479525966440240574482610898255854235249016795936825856690749440⟩,
  ⟨⟨⟨![3093, 3399, 4563, 4665, 5880], 6⟩, [⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨10, by decide⟩],
    14134775254479525966440240574482436673686586863184990961952086039531094016⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0168_fast : w150D5Packet0168.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0168_checked : w150D5Packet0168.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0168_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0168_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0168) 96745881600000000 9341373984 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0169 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2940, 3654, 4410, 4614, 5982], 6⟩, [⟨![456, 660, 735, 735, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨12, by decide⟩],
    14134775254479525966440240574482436673686586863184991257098865318977077248⟩,
  ⟨⟨⟨![5195, 5493, 6379, 6827, 8506], 9⟩, [⟨![613, 613, 676, 786, 912], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 2, 5, 3], ![0, 6, 7, 3, 4], ![0, 6, 7, 5, 3], ![0, 6, 7, 4, 8], ![0, 6, 2, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1116, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨47, 0⟩, ⟨0, 110⟩, ⟨0, 110⟩], ⟨0, 170628⟩⟩, [0], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 0⟩, ⟨0, 157⟩, ⟨0, 63⟩], ⟨0, 223080⟩⟩, [1], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 157⟩, ⟨0, 63⟩], ⟨0, 223080⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [2], [6]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨161, 0⟩, ⟨59, 0⟩], ⟨227544, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 45228⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨85314, 0⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 157⟩, ⟨0, 55⟩], ⟨0, 216792⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2], [3, 3, 3, 4], [5, 6, 7], [8, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨3, by decide⟩],
    14134775254479525966440240574482436673683990714755723548137820791366483968⟩,
  ⟨⟨⟨![7074, 8188, 9048, 9724, 12766], 13⟩, [⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 660, 735, 735, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 2, 6, 5], ![0, 1, 7, 6, 5], ![0, 1, 7, 5, 3], ![0, 8, 7, 5, 3], ![0, 8, 9, 7, 3], ![0, 8, 7, 6, 5], ![0, 8, 10, 6, 5], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 3], ![0, 11, 2, 6, 5], ![0, 11, 10, 6, 5], ![0, 11, 12, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨37116, 0⟩⟩, [0, 9], [1, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨105252, 0⟩⟩, [0, 9], [2, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨102, 0⟩, ⟨8, 0⟩], ⟨111540, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨77202, 0⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 65028⟩⟩, [0, 1, 2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 106⟩], ⟨0, 111540⟩⟩, [0, 1, 2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 98⟩], ⟨0, 198744⟩⟩, [0, 1, 2, 3, 4], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨59, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨107892, 0⟩⟩, [1, 10], [2, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨0, 58740⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨61380, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨44340, 0⟩⟩, [5, 6], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 106⟩, ⟨0, 114⟩], ⟨0, 223080⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 8⟩], ⟨0, 111540⟩⟩, [7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨51, 0⟩, ⟨94, 0⟩, ⟨0, 8⟩], ⟨87204, 0⟩⟩, [9, 10, 11], [12]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 47⟩], ⟨0, 158658⟩⟩, [9, 10, 11], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 105252⟩⟩, [12], [13]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 6, 6, 6], [7, 2, 3, 4, 4, 5, 5, 6, 6, 6, 6, 6], [2, 3, 4, 4, 5, 5, 6, 6, 6, 6, 6], [8, 4, 4, 5, 5, 6, 6, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6, 6, 6], [9, 10, 10, 11, 11, 11, 11, 11], [10, 10, 11, 11, 11, 11, 11], [12, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13], [0, 1, 14, 15], [7, 14, 15], [14, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨0, by decide⟩],
    14134775254479525966440240574482436673683990714755723843284600070812467200⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0169_fast : w150D5Packet0169.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0169_checked : w150D5Packet0169.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0169_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0169_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0169) 96745881600000000 21380029248 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0170 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7089, 7387, 8195, 8659, 11870], 12⟩, [⟨![660, 660, 676, 676, 928], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![617, 617, 676, 676, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 8], ![0, 5, 2, 3, 4], ![0, 5, 7, 2, 4], ![0, 5, 7, 9, 8], ![0, 5, 7, 9, 4], ![0, 10, 1, 2, 4], ![0, 10, 11, 9, 8], ![0, 10, 7, 2, 4], ![0, 10, 7, 9, 8], ![0, 10, 7, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨47, 0⟩], ⟨105252, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 98⟩], ⟨0, 176028⟩⟩, [0], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 105252⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 107892⟩⟩, [1], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 107892⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨37116, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨153, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨107892, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 2773⟩, ⟨3009, 0⟩, ⟨408, 0⟩, ⟨0, 0⟩], ⟨431568, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 59⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 107892⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 98⟩], ⟨0, 103428⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 4⟩], ⟨34476, 0⟩⟩, [6], [8, 9, 10]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 8⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨68952, 0⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [8], [10]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 0⟩⟩, [9], [10]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [2, 3, 3, 3, 4, 4, 4, 4, 4], [5, 5, 5, 4, 4, 4, 4, 4], [6, 7, 4, 4, 4, 4, 4], [8, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [9, 10, 10, 10], [11, 11, 11], [12, 13], [14], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨11, by decide⟩],
    14134775254479525966440240574482436673683990714755723861713329746012536832⟩,
  ⟨⟨⟨![2603, 2705, 3743, 3845, 5104], 5⟩, [⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨12, by decide⟩],
    14134775254479525966440240574482349561400655102938344338052583506868961280⟩,
  ⟨⟨⟨![2552, 2654, 3743, 3896, 5155], 5⟩, [⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨13, by decide⟩],
    14134775254479525966440240574482349561400655112841864652335625706028400640⟩,
  ⟨⟨⟨![2450, 2552, 3845, 3896, 5257], 5⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨14, by decide⟩],
    14134775254479525966440240574482349561400655112842015768063075335651983360⟩,
  ⟨⟨⟨![3464, 4178, 5060, 5264, 7234], 7⟩, [⟨![456, 660, 735, 735, 1014], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 2, 6, 4], ![0, 5, 6, 3, 4], ![0, 1, 2, 6, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 5628⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1], [2, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1572⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [1, 2, 3], [4, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨19, by decide⟩],
    14134775254479525966440240574482349561400655102938344633199362786314944512⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0170_fast : w150D5Packet0170.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0170_checked : w150D5Packet0170.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0170_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0170_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0170) 96745881600000000 5256405696 = true := by decide +kernel

end Goldbach.DS7.Finite

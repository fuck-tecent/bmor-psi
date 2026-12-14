import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data014
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data015

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data028 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0103 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5607, 5829, 5976, 6852, 8136], 9⟩, [⟨![660, 660, 660, 720, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 3], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨32460, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨23880, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨35100, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨23880, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨32, by decide⟩],
    14134775254479530674266542114493183775097921640998753314839687688439726080⟩,
  ⟨⟨⟨![5571, 5817, 6012, 6828, 8172], 9⟩, [⟨![660, 660, 672, 696, 912], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![615, 615, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 3], ![0, 7, 8, 6, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨6096, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 28848⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨8736, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 26208⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨38, by decide⟩],
    14134775254479530674266542114493183775097921640998828872703409204716634112⟩,
  ⟨⟨⟨![4860, 5028, 5328, 6120, 7464], 8⟩, [⟨![621, 621, 660, 786, 912], 1⟩, ⟨![615, 615, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 16848⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 16848⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 15276⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨42, by decide⟩],
    14134775254479530674266542114493009550526058120505535624904404139392368640⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0103_fast : w150D5Packet0103.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0103_checked : w150D5Packet0103.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0103_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0103_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0103) 96745881600000000 469794816 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0104 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6804, 7584, 7992, 9096, 11724], 12⟩, [⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 5, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨7368, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 60840⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 32⟩], ⟨0, 53472⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 40110⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩], ⟨0, 47478⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1926⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 0, 0], [0, 0], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨7, by decide⟩],
    14134775254479530674266542114493009550526058120505535920051183418838351872⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0104_fast : w150D5Packet0104.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0104_checked : w150D5Packet0104.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0104_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0104_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0104) 96745881600000000 1805276160 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0105 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9570, 9962, 10656, 11580, 15832], 16⟩, [⟨![660, 660, 660, 676, 944], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 5, 4], ![0, 7, 10, 9, 4], ![0, 11, 6, 3, 4], ![0, 11, 8, 3, 4], ![0, 11, 8, 9, 4], ![0, 11, 12, 6, 4], ![0, 11, 12, 9, 4], ![0, 11, 12, 13, 9], ![0, 14, 1, 5, 4], ![0, 14, 1, 6, 4], ![0, 14, 10, 5, 4], ![0, 14, 10, 9, 4], ![0, 14, 12, 6, 4], ![0, 14, 12, 9, 4], ![0, 14, 12, 13, 9], ![0, 14, 15, 1, 6], ![0, 14, 15, 12, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 660⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 9⟩], ⟨0, 13344⟩⟩, [0, 1, 15], [2, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩], ⟨98964, 0⟩⟩, [0, 1, 2, 15, 16], [3, 4, 5, 6, 7, 8, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 6⟩], ⟨32244, 0⟩⟩, [0, 1, 2, 15, 16, 22], [9, 10, 11, 12, 13, 14, 19, 20, 21, 23]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 18⟩], ⟨0, 33948⟩⟩, [0, 1, 2], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [3, 4, 7, 17], [5, 6, 8, 18]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨13860, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [3, 4, 5, 6, 7, 8, 17, 18], [9, 10, 11, 12, 13, 14, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 112356⟩⟩, [3, 4, 5, 6, 7, 8], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12540⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨13344, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 96⟩], ⟨0, 137496⟩⟩, [9], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 39036⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 74736⟩⟩, [10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 4056⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 96⟩], ⟨0, 64896⟩⟩, [12], [14]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 11⟩, ⟨0, 18⟩], ⟨0, 33948⟩⟩, [15, 16], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 67⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 112356⟩⟩, [17, 18], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨660, 0⟩, ⟨2255, 0⟩, ⟨294, 0⟩], ⟨2122644, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨660, 0⟩, ⟨2255, 0⟩, ⟨0, 246⟩], ⟨1757604, 0⟩⟩, [19], [21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 39036⟩⟩, [19, 20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨60, 0⟩, ⟨205, 0⟩, ⟨0, 123⟩], ⟨91752, 0⟩⟩, [20], [21]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 5, 5, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 5, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13], [9, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13], [15, 16, 13, 13, 13, 13, 13, 13, 13, 13, 13], [17, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13], [1, 2, 2, 3, 3, 3, 18, 18], [2, 2, 3, 3, 3, 18, 18], [5, 7, 7, 7, 19, 19], [7, 7, 7, 19, 19], [20, 21, 22, 22], [23, 22, 22], [22, 22], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨6, by decide⟩],
    14134775254479530674266542114493009550526058120505535938479913094038421504⟩,
  ⟨⟨⟨![3816, 4944, 5328, 6120, 8592], 8⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 10560⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 8988⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨10, by decide⟩],
    14134775254479530674266542114492922438242722518591677024248988333500268544⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0105_fast : w150D5Packet0105.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0105_checked : w150D5Packet0105.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0105_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0105_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0105) 96745881600000000 1650631680 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0106 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6168, 6888, 7992, 9096, 13056], 12⟩, [⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![513, 513, 672, 786, 1116], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩, ⟨![558, 558, 672, 696, 1116], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 3], ![0, 7, 10, 8, 3], ![0, 7, 10, 6, 3], ![0, 11, 2, 3, 4], ![0, 11, 8, 3, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨19, 0⟩, ⟨0, 11⟩, ⟨4, 0⟩, ⟨0, 30⟩], ⟨0, 16788⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 6504⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 6000⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 26724⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 26⟩, ⟨34, 0⟩], ⟨9564, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 252⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 49164⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨5, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨29292, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 11472⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩], ⟨0, 4932⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [3, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [9, 7, 7, 7], [7, 7, 7], [1, 1], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨22, by decide⟩],
    14134775254479530674266542114492922438242722518591677042677718008700338176⟩,
  ⟨⟨⟨![4128, 5112, 5328, 5952, 8280], 8⟩, [⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 12336⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 16392⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 15072⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨26, by decide⟩],
    14134775254479530674266542114492922438240126360258889296151680886176219136⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0106_fast : w150D5Packet0106.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0106_checked : w150D5Packet0106.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0106_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0106_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0106) 96745881600000000 2148415488 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0107 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5916, 7584, 7992, 9096, 12612], 12⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 3], ![0, 7, 10, 8, 3], ![0, 7, 10, 6, 3], ![0, 11, 2, 3, 4], ![0, 11, 8, 3, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 19632⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨8568, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 28368⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨31512, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 11472⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [3, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [1, 1], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨9, by decide⟩],
    14134775254479530674266542114492922438240126370162409610434723085335658496⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0107_fast : w150D5Packet0107.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0107_checked : w150D5Packet0107.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0107_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0107_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0107) 96745881600000000 432718848 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0108 : List (ChamberPacket 4) := [
  ⟨⟨⟨![10914, 12406, 13320, 14096, 21264], 20⟩, [⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 10], ![0, 7, 8, 10, 4], ![0, 7, 11, 5, 4], ![0, 7, 11, 10, 4], ![0, 7, 12, 9, 10], ![0, 7, 12, 11, 10], ![0, 13, 7, 8, 9], ![0, 13, 7, 12, 9], ![0, 13, 14, 8, 9], ![0, 13, 14, 15, 9], ![0, 13, 16, 12, 9], ![0, 13, 16, 15, 9], ![0, 14, 6, 3, 4], ![0, 14, 8, 3, 4], ![0, 14, 8, 9, 10], ![0, 14, 8, 10, 4], ![0, 14, 17, 6, 4], ![0, 14, 17, 10, 4], ![0, 14, 17, 18, 10], ![0, 14, 15, 9, 10], ![0, 14, 15, 18, 10], ![0, 19, 12, 9, 10], ![0, 19, 12, 11, 10], ![0, 19, 16, 12, 9], ![0, 19, 16, 15, 9], ![0, 19, 15, 9, 10], ![0, 19, 15, 18, 10]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 15072⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨16392, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 71⟩, ⟨0, 71⟩, ⟨0, 55⟩], ⟨0, 140340⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 51⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 70980⟩⟩, [0, 1, 2], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [0, 1, 2], [18, 19, 20, 21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 143172⟩⟩, [0, 1, 2], [27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 18516⟩⟩, [3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 191⟩, ⟨0, 213⟩, ⟨0, 165⟩], ⟨0, 406500⟩⟩, [3, 4], [8, 9]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨0, 243⟩, ⟨0, 243⟩, ⟨0, 209⟩], ⟨0, 495084⟩⟩, [3, 4], [10, 11]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 4⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨12600, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨61, 0⟩, ⟨0, 0⟩], ⟨47760, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 23], [15, 16, 17, 24, 25, 26, 27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 464⟩, ⟨0, 277⟩, ⟨0, 396⟩], ⟨0, 809856⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 82⟩, ⟨0, 412⟩, ⟨0, 247⟩, ⟨0, 352⟩], ⟨0, 721272⟩⟩, [5], [7]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨4, 0⟩, ⟨0, 183⟩, ⟨0, 0⟩], ⟨0, 128760⟩⟩, [5, 6, 7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 16392⟩⟩, [5, 6, 7, 12, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26], [10, 11, 13, 16, 17, 27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨420, 0⟩, ⟨233, 0⟩, ⟨352, 0⟩], ⟨696072, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 199⟩, ⟨153, 0⟩, ⟨0, 165⟩], ⟨0, 148980⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 199⟩, ⟨0, 12⟩, ⟨0, 165⟩], ⟨0, 257880⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨23520, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 86⟩, ⟨16, 0⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 86940⟩⟩, [12, 13, 14, 15, 16, 17], [27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [16, 27, 28, 29], [17, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 366⟩, ⟨0, 1026⟩, ⟨0, 2621⟩, ⟨0, 660⟩], ⟨0, 3069120⟩⟩, [18], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨60, 0⟩, ⟨205, 0⟩, ⟨0, 123⟩], ⟨91752, 0⟩⟩, [18], [22, 23, 24]⟩,
      ⟨⟨![⟨0, 122⟩, ⟨0, 326⟩, ⟨0, 819⟩, ⟨0, 326⟩], ⟨0, 1048056⟩⟩, [18], [25, 26]⟩,
      ⟨⟨![⟨0, 114⟩, ⟨0, 318⟩, ⟨0, 811⟩, ⟨0, 216⟩], ⟨0, 958416⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 94⟩, ⟨0, 239⟩, ⟨0, 64⟩], ⟨0, 283104⟩⟩, [19], [21]⟩,
      ⟨⟨![⟨246, 0⟩, ⟨906, 0⟩, ⟨2501, 0⟩, ⟨0, 0⟩], ⟨2393760, 0⟩⟩, [19, 20, 21], [22, 23, 24]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨294, 0⟩, ⟨787, 0⟩, ⟨192, 0⟩], ⟨896352, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 11256⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 61⟩], ⟨0, 60336⟩⟩, [22], [24]⟩,
      ⟨⟨![⟨0, 82⟩, ⟨0, 286⟩, ⟨0, 779⟩, ⟨0, 82⟩], ⟨0, 806712⟩⟩, [22, 23, 24], [25, 26]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨35, 0⟩, ⟨0, 144⟩], ⟨0, 73824⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 30⟩, ⟨45, 0⟩], ⟨13260, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 34380⟩⟩, [27, 28], [29, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨46, 0⟩, ⟨3, 0⟩], ⟨36348, 0⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨46, 0⟩, ⟨0, 69⟩], ⟨0, 12324⟩⟩, [31], [32]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 6, 6, 6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [6, 6, 6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 13, 14, 14, 15, 15, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [16, 14, 14, 15, 15, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [14, 14, 15, 15, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [17, 18, 18, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [18, 18, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [14, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [15, 10, 10, 11, 11, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [10, 10, 11, 11, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [11, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [21, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [22, 22, 22, 23, 23, 23, 24, 24, 15, 15, 15, 15, 15, 15], [25, 26, 27, 27, 27, 11, 11, 15, 15, 15, 15, 15, 15], [28, 27, 27, 27, 11, 11, 15, 15, 15, 15, 15, 15], [27, 27, 27, 11, 11, 15, 15, 15, 15, 15, 15], [29, 30, 31, 31, 15, 15, 15, 15, 15, 15], [11, 31, 31, 15, 15, 15, 15, 15, 15], [31, 31, 15, 15, 15, 15, 15, 15], [32, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [33, 34, 34, 21, 21], [34, 34, 21, 21], [21, 35, 35], [35, 35], [36], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨12, by decide⟩],
    14134775254479530674266542114492922438240126360258889314580410561376288768⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0108_fast : w150D5Packet0108.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0108_checked : w150D5Packet0108.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0108_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0108_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0108) 96745881600000000 2415826944 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0109 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9504, 10764, 11988, 13236, 19308], 18⟩, [⟨![558, 558, 660, 786, 1038], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![558, 558, 672, 696, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 2, 6, 3], ![0, 1, 7, 3, 4], ![0, 1, 7, 8, 4], ![0, 1, 9, 6, 3], ![0, 1, 9, 7, 3], ![0, 1, 10, 5, 4], ![0, 1, 10, 8, 4], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 2, 6, 3], ![0, 11, 12, 3, 4], ![0, 11, 13, 6, 3], ![0, 11, 13, 12, 3], ![0, 11, 12, 5, 4], ![0, 11, 12, 14, 5], ![0, 15, 7, 3, 4], ![0, 15, 7, 8, 4], ![0, 15, 12, 3, 4], ![0, 15, 10, 5, 4], ![0, 15, 10, 8, 4], ![0, 15, 12, 5, 4], ![0, 15, 12, 14, 5], ![0, 15, 16, 10, 5], ![0, 15, 16, 14, 5], ![0, 17, 9, 6, 3], ![0, 17, 9, 7, 3], ![0, 17, 13, 6, 3], ![0, 17, 13, 12, 3], ![0, 17, 15, 7, 3], ![0, 17, 15, 12, 3]], [
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨32, 0⟩], ⟨25152, 0⟩⟩, [0, 9], [1, 10]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 32⟩], ⟨0, 25152⟩⟩, [0, 9], [2, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 10560⟩⟩, [0, 1, 2, 5, 26], [3, 4, 6, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [0, 1, 2], [5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [0, 1, 2], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 20, 21, 24, 26, 27, 30], [9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 23, 25, 28, 29, 31]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 27960⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 27], [17, 18, 19, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [15, 16, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 33336⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 36⟩], ⟨0, 28296⟩⟩, [1, 10], [2, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 47⟩, ⟨30, 0⟩], ⟨0, 7440⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 30⟩], ⟨0, 12360⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩], ⟨34800, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨38, 0⟩], ⟨41088, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 11472⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [9, 10, 11, 13, 28], [12, 14, 29]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 20544⟩⟩, [9, 10, 11], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 10104⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16, 28, 29], [17, 18, 19, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16], [20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 13704⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 40704⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨21732, 0⟩⟩, [12], [15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨23964, 0⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨4992, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨39588, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨31836, 0⟩⟩, [17, 18, 19], [20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 50808⟩⟩, [17, 18, 19], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 17⟩], ⟨0, 25908⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨6108, 0⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36300⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨0, 1644⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩], ⟨12036, 0⟩⟩, [22, 23], [24, 25]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 2, 2, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [2, 2, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [10, 11, 11, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [11, 11, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [2, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [14, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [0, 1, 15, 16, 16, 7, 7, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [9, 15, 16, 16, 7, 7, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [15, 16, 16, 7, 7, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [20, 20, 21, 21, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [15, 22, 22, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [22, 22, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [23, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [24, 5, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [5, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [27, 5, 5, 28, 28, 29, 29, 29, 29, 29, 29], [5, 5, 28, 28, 29, 29, 29, 29, 29, 29], [30, 31, 31, 29, 29, 29, 29, 29, 29], [31, 31, 29, 29, 29, 29, 29, 29], [5, 29, 29, 29, 29, 29, 29], [29, 29, 29, 29, 29, 29], [2, 5, 5, 6, 6], [5, 5, 6, 6], [15, 17, 17], [17, 17], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨18, by decide⟩],
    14134775254479530674266542114492922438240126370162409628863452760535728128⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0109_fast : w150D5Packet0109.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0109_checked : w150D5Packet0109.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0109_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0109_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0109) 96745881600000000 687771648 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0110 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7932, 9204, 10656, 11856, 17952], 16⟩, [⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![558, 558, 672, 696, 1116], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![513, 513, 672, 786, 1116], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 11, 4], ![0, 9, 12, 5, 4], ![0, 9, 12, 11, 4], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 13, 10, 11, 4], ![0, 13, 14, 7, 4], ![0, 13, 14, 11, 4], ![0, 15, 8, 5, 4], ![0, 15, 8, 7, 4], ![0, 15, 12, 5, 4], ![0, 15, 12, 11, 4], ![0, 15, 14, 7, 4], ![0, 15, 14, 11, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0, 2, 3, 6, 8, 9, 12, 13, 14, 15, 16, 17], [1, 4, 5, 7, 10, 11, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨10308, 0⟩⟩, [0, 1, 4, 18], [2, 3, 5, 19]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 43140⟩⟩, [0, 1, 2, 12], [3, 4, 5, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 11718⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨6504, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 34368⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [10, 11, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩], ⟨14112, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 19⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 51912⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 40656⟩⟩, [8, 12, 13, 14], [9, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [10, 18, 19, 20], [11, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22026⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 45624⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [16, 22], [17, 23]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨31422, 0⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 2⟩], ⟨7824, 0⟩⟩, [20, 21], [22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [8, 0, 0, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [0, 0, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [9, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [2, 10, 10, 8, 8, 0, 0, 0, 0, 0, 0], [10, 10, 8, 8, 0, 0, 0, 0, 0, 0], [8, 11, 11, 0, 0, 0, 0, 0, 0], [11, 11, 0, 0, 0, 0, 0, 0], [12, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 13, 13, 9, 9], [13, 13, 9, 9], [9, 14, 14], [14, 14], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨14, by decide⟩],
    14134775254479530674266542114492878882099756638468353730151505990065848320⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0110_fast : w150D5Packet0110.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0110_checked : w150D5Packet0110.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0110_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0110_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0110) 96745881600000000 592966656 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0111 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6270, 7370, 7992, 8144, 13424], 12⟩, [⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩, ⟨![564, 564, 672, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 1, 6, 7, 4], ![0, 1, 3, 7, 4], ![0, 1, 3, 8, 7], ![0, 9, 3, 7, 4], ![0, 9, 3, 8, 7], ![0, 9, 10, 8, 7], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 9, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨708, 0⟩⟩, [0, 9], [1, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨34380, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨6744, 0⟩⟩, [0, 1, 2, 3, 4, 5, 9, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨41, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨77400, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 12⟩], ⟨0, 2172⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨43, 0⟩, ⟨0, 72⟩], ⟨0, 19776⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨75, 0⟩, ⟨115, 0⟩, ⟨0, 0⟩], ⟨159072, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 28896⟩⟩, [6, 7, 8], [9, 10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 8, 9, 9, 9], [8, 9, 9, 9], [9, 9, 9], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨26, by decide⟩],
    14134775254479530674266542114492878882097160480135566002054198542741798912⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0111_fast : w150D5Packet0111.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0111_checked : w150D5Packet0111.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0111_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0111_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0111) 96745881600000000 20275200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0112 : List (ChamberPacket 4) := [
  ⟨⟨⟨![10290, 12230, 13320, 13712, 22448], 20⟩, [⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩, ⟨![564, 564, 672, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![558, 558, 672, 696, 1116], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 4], ![0, 1, 3, 7, 6], ![0, 1, 8, 5, 4], ![0, 1, 8, 6, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 5, 4], ![0, 9, 10, 11, 4], ![0, 9, 12, 3, 4], ![0, 9, 12, 11, 4], ![0, 9, 12, 11, 13], ![0, 9, 10, 11, 13], ![0, 9, 10, 14, 13], ![0, 12, 3, 6, 4], ![0, 12, 3, 7, 6], ![0, 12, 15, 6, 4], ![0, 12, 15, 11, 4], ![0, 12, 15, 11, 13], ![0, 12, 15, 16, 13], ![0, 12, 17, 7, 6], ![0, 12, 17, 15, 6], ![0, 12, 17, 15, 16], ![0, 18, 8, 5, 4], ![0, 18, 8, 6, 4], ![0, 18, 10, 5, 4], ![0, 18, 10, 11, 4], ![0, 18, 15, 6, 4], ![0, 18, 15, 11, 4], ![0, 18, 10, 11, 13], ![0, 18, 10, 14, 13], ![0, 18, 15, 11, 13], ![0, 18, 15, 16, 13], ![0, 18, 19, 14, 13], ![0, 18, 19, 16, 13]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨708, 0⟩⟩, [0, 2, 3, 6], [1, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [0, 1, 4, 24], [2, 3, 5, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨34380, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 0⟩], ⟨0, 82800⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 4728⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 10, 15, 16, 21], [8, 9, 11, 17, 18, 22, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 10116⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [13, 14, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 12⟩], ⟨0, 2172⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩], ⟨30912, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨49, 0⟩, ⟨46, 0⟩, ⟨46, 0⟩], ⟨114264, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 51336⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 13788⟩⟩, [8, 24, 25, 26], [9, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1812⟩⟩, [8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 15768⟩⟩, [8, 9, 24, 25, 26, 27, 28, 29], [13, 14, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1796⟩⟩, [10, 15, 16, 21], [12, 19, 20, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 6708⟩⟩, [10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23], [13, 14, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 2⟩], ⟨0, 10332⟩⟩, [11, 17, 18, 22], [12, 19, 20, 23]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 10⟩, ⟨0, 5⟩], ⟨0, 19068⟩⟩, [13, 30, 32, 33], [14, 31, 34, 35]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨46, 0⟩, ⟨0, 72⟩], ⟨0, 17760⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 147⟩, ⟨0, 141⟩, ⟨0, 98⟩, ⟨0, 0⟩], ⟨0, 227712⟩⟩, [15, 16], [21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 31⟩, ⟨0, 37⟩, ⟨0, 80⟩, ⟨17, 0⟩], ⟨0, 80484⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 84828⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 48⟩, ⟨0, 5⟩, ⟨0, 51⟩], ⟨0, 95160⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨147, 0⟩, ⟨159, 0⟩, ⟨245, 0⟩, ⟨0, 0⟩], ⟨336612, 0⟩⟩, [19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 40⟩, ⟨0, 44⟩, ⟨0, 42⟩, ⟨0, 25⟩], ⟨0, 92700⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 2⟩, ⟨46, 0⟩, ⟨0, 5⟩], ⟨21852, 0⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 67⟩, ⟨0, 40⟩, ⟨0, 40⟩], ⟨0, 128124⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12540, 0⟩⟩, [30, 31, 34], [32, 33, 35]⟩,
      ⟨⟨![⟨0, 136⟩, ⟨0, 126⟩, ⟨0, 85⟩, ⟨0, 85⟩], ⟨0, 261456⟩⟩, [30, 31, 32], [33, 34, 35]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [7, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [0, 5, 5, 4, 4, 4, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [5, 5, 4, 4, 4, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [11, 12, 12, 12, 13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [12, 12, 12, 13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [5, 14, 15, 15, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [16, 15, 15, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [15, 15, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [17, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [18, 5, 5, 14, 14, 19, 19, 19, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [5, 5, 14, 14, 19, 19, 19, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [21, 16, 16, 22, 22, 22, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [16, 16, 22, 22, 22, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [23, 24, 24, 24, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [24, 24, 24, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [5, 14, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [16, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [1, 25, 25, 11, 11, 13, 13, 13, 13, 13, 13], [25, 25, 11, 11, 13, 13, 13, 13, 13, 13], [11, 26, 26, 13, 13, 13, 13, 13, 13], [26, 26, 13, 13, 13, 13, 13, 13], [27, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [17, 28, 28, 29, 29], [28, 28, 29, 29], [29, 17, 17], [17, 17], [28], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨18, by decide⟩],
    14134775254479530674266542114492878882097160490039086316337240741901238272⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0112_fast : w150D5Packet0112.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0112_checked : w150D5Packet0112.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0112_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0112_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0112) 96745881600000000 140138496 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0113 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5937, 6867, 7968, 8844, 13584], 12⟩, [⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 9, 6, 4], ![0, 10, 9, 11, 6], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 29232⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨10602, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 40452⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 31716⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 42936⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 45420⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1242⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 42276⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨40452, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3, 6, 6, 7, 7], [6, 6, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨1, by decide⟩],
    14134775254479530674266542114492857104028273698406692074176630356900315136⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0113_fast : w150D5Packet0113.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0113_checked : w150D5Packet0113.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0113_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0113_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0113) 96745881600000000 314896896 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0114Packet : ChamberPacket 4 :=
  ⟨⟨⟨![11196, 13040, 15316, 16468, 26780], 23⟩, [⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 672, 676, 1136], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![456, 596, 672, 676, 1200], 1⟩, ⟨![526, 526, 672, 676, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![477, 477, 660, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 9, 10], ![0, 7, 8, 4, 10], ![0, 7, 11, 9, 10], ![0, 7, 11, 12, 9], ![0, 7, 11, 3, 4], ![0, 7, 11, 4, 10], ![0, 13, 8, 9, 10], ![0, 13, 8, 4, 10], ![0, 13, 14, 9, 10], ![0, 13, 14, 15, 10], ![0, 13, 4, 15, 10], ![0, 13, 4, 16, 15], ![0, 17, 7, 8, 9], ![0, 17, 7, 12, 9], ![0, 17, 13, 8, 9], ![0, 17, 13, 14, 9], ![0, 17, 18, 12, 9], ![0, 17, 18, 14, 9], ![0, 17, 18, 19, 14], ![0, 17, 20, 13, 14], ![0, 17, 20, 19, 14], ![0, 17, 7, 2, 4], ![0, 17, 7, 8, 4], ![0, 17, 5, 2, 4], ![0, 17, 5, 6, 4], ![0, 17, 13, 8, 4], ![0, 17, 13, 4, 16], ![0, 17, 21, 13, 16], ![0, 17, 21, 20, 13], ![0, 17, 21, 6, 4], ![0, 17, 21, 4, 16], ![0, 21, 13, 14, 15], ![0, 21, 13, 16, 15], ![0, 21, 22, 14, 15], ![0, 21, 22, 19, 14], ![0, 21, 20, 13, 14], ![0, 21, 20, 19, 14]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨15240, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨42372, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨57600, 0⟩⟩, [0, 1, 2], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨20, 0⟩, ⟨3, 0⟩], ⟨16824, 0⟩⟩, [0, 1, 2], [16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩], ⟨26448, 0⟩⟩, [0, 1, 2], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨89, 0⟩], ⟨125724, 0⟩⟩, [0, 1, 2], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨5340, 0⟩⟩, [1, 27], [2, 28]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨32, 0⟩, ⟨26, 0⟩, ⟨39, 0⟩], ⟨91404, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1543, 0⟩, ⟨854, 0⟩, ⟨663, 0⟩, ⟨663, 0⟩], ⟨2160972, 0⟩⟩, [3], [6, 7]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨51, 0⟩, ⟨26, 0⟩, ⟨39, 0⟩], ⟨118536, 0⟩⟩, [3], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨6660, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨5388, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 27132⟩⟩, [3, 4, 5, 6, 7, 8, 9], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨26, 0⟩], ⟨0, 40944⟩⟩, [3, 4, 5, 6, 7, 8, 9], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [4, 6, 7], [5, 8, 9]⟩,
      ⟨⟨![⟨128, 0⟩, ⟨76, 0⟩, ⟨0, 0⟩, ⟨0, 663⟩], ⟨0, 339660⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 26⟩, ⟨0, 39⟩], ⟨0, 37140⟩⟩, [4, 5], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨34, 0⟩, ⟨0, 51⟩], ⟨0, 12036⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨34, 0⟩, ⟨51, 0⟩], ⟨56916, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨13, 0⟩, ⟨0, 255⟩, ⟨13, 0⟩], ⟨0, 161640⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨6660, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 255⟩, ⟨26, 0⟩], ⟨0, 154980⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨5, 0⟩, ⟨0, 1⟩], ⟨1560, 0⟩⟩, [10, 11, 12, 13, 14, 15, 35, 36, 37], [16, 17, 18, 19, 20, 21, 22, 23, 24, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 19⟩], ⟨0, 41040⟩⟩, [10, 11, 12, 13, 14, 15], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 15084⟩⟩, [10, 11, 12, 13, 14, 15], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 16⟩, ⟨0, 51⟩, ⟨0, 10⟩], ⟨0, 63828⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 0⟩, ⟨76, 0⟩, ⟨0, 153⟩], ⟨0, 46884⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨8, 0⟩], ⟨3684, 0⟩⟩, [16, 17, 20], [18, 19, 21]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 153⟩, ⟨455, 0⟩, ⟨0, 0⟩], ⟨188580, 0⟩⟩, [16, 17], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨32, 0⟩], ⟨0, 73188⟩⟩, [16, 17, 20], [22, 23, 24]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩], ⟨0, 14136⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨6, 0⟩], ⟨0, 32244⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 55⟩, ⟨173, 0⟩, ⟨0, 19⟩], ⟨61968, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 53⟩, ⟨175, 0⟩, ⟨0, 35⟩], ⟨54600, 0⟩⟩, [18, 19], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 19⟩], ⟨0, 107664⟩⟩, [18, 19, 21], [22, 23, 24]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨33, 0⟩, ⟨0, 385⟩, ⟨42, 0⟩], ⟨0, 225708⟩⟩, [20, 21, 22], [23, 24]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 17⟩, ⟨135, 0⟩, ⟨0, 17⟩], ⟨72288, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨38, 0⟩, ⟨57, 0⟩], ⟨66804, 0⟩⟩, [25, 27, 28], [26, 33, 34]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 19⟩, ⟨0, 304⟩, ⟨0, 304⟩], ⟨0, 450300⟩⟩, [25, 26], [27, 28]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨152, 0⟩], ⟨84132, 0⟩⟩, [25, 26], [29, 30]⟩,
      ⟨⟨![⟨0, 880⟩, ⟨0, 1045⟩, ⟨0, 0⟩, ⟨608, 0⟩], ⟨0, 613092⟩⟩, [25, 26], [31, 32]⟩,
      ⟨⟨![⟨0, 96⟩, ⟨0, 57⟩, ⟨0, 304⟩, ⟨0, 0⟩], ⟨0, 282036⟩⟩, [25, 26], [33, 34]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨38, 0⟩], ⟨54948, 0⟩⟩, [25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨70, 0⟩, ⟨19, 0⟩, ⟨342, 0⟩, ⟨361, 0⟩], ⟨517104, 0⟩⟩, [27, 28], [29, 30]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨0, 0⟩, ⟨1045, 0⟩, ⟨1083, 0⟩], ⟨1509588, 0⟩⟩, [27, 28], [31, 32]⟩,
      ⟨⟨![⟨0, 1798⟩, ⟨0, 1045⟩, ⟨0, 5814⟩, ⟨0, 361⟩], ⟨0, 5593752⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨0, 880⟩, ⟨0, 1045⟩, ⟨0, 0⟩, ⟨0, 361⟩], ⟨0, 1268136⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 19⟩, ⟨0, 114⟩, ⟨0, 19⟩], ⟨0, 116280⟩⟩, [29, 30], [33, 34]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 1045⟩, ⟨5225, 0⟩, ⟨0, 361⟩], ⟨2619264, 0⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 0⟩, ⟨0, 1045⟩, ⟨0, 114⟩], ⟨0, 854544⟩⟩, [31, 32], [33, 34]⟩,
      ⟨⟨![⟨1794, 0⟩, ⟨969, 0⟩, ⟨6194, 0⟩, ⟨1539, 0⟩], ⟨6598320, 0⟩⟩, [33], [34]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨187, 0⟩, ⟨0, 935⟩, ⟨35, 0⟩], ⟨0, 511512⟩⟩, [35], [36]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 187⟩, ⟨0, 0⟩, ⟨0, 35⟩], ⟨0, 105588⟩⟩, [35, 36], [37, 38]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨110, 0⟩, ⟨385, 0⟩, ⟨0, 42⟩], ⟨225708, 0⟩⟩, [37, 38], [39, 40]⟩,
      ⟨⟨![⟨385, 0⟩, ⟨0, 935⟩, ⟨0, 935⟩, ⟨0, 23⟩], ⟨0, 925248⟩⟩, [39], [40]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 15, 15, 16, 16, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [15, 15, 16, 16, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [17, 14, 14, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 14, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [18, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [19, 20, 20, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [20, 20, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [21, 25, 25, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [25, 25, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [27, 28, 28, 29, 29, 29, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [28, 28, 29, 29, 29, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [33, 34, 34, 34, 35, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [34, 34, 34, 35, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [28, 30, 36, 36, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [35, 36, 36, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [36, 36, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [37, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 43, 43, 43, 43], [39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 43, 43, 43, 43], [6, 44, 44, 45, 45, 38, 38, 43, 43, 43, 43, 43, 43], [44, 44, 45, 45, 38, 38, 43, 43, 43, 43, 43, 43], [46, 47, 47, 48, 48, 43, 43, 43, 43, 43, 43], [47, 47, 48, 48, 43, 43, 43, 43, 43, 43], [49, 50, 50, 43, 43, 43, 43, 43, 43], [50, 50, 43, 43, 43, 43, 43, 43], [51, 43, 43, 43, 43, 43, 43], [43, 43, 43, 43, 43, 43], [52, 53, 53, 22, 22], [53, 53, 22, 22], [22, 54, 54], [54, 54], [55], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨13, by decide⟩],
    14134775254479530674266542114492857104028273698406843189904079986523897856⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_misc : w150D5Packet0114Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_vertices01 : sliceAll w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_vertices02 : sliceAll w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_vertices03 : sliceAll w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_vertices04 : sliceAll w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_vertices05 : sliceAll w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_vertices06 : sliceAll w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 20 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_vertices_all : sliceLedger w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D5Packet0114_vertices01, w150D5Packet0114_vertices02, w150D5Packet0114_vertices03, w150D5Packet0114_vertices04, w150D5Packet0114_vertices05, w150D5Packet0114_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_vertices_all_standard : sliceLedger w150D5Packet0114Packet.geometry.vertices (w150D5Packet0114Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D5Packet0114_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes01 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes02 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes03 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes04 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes05 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes06 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes07 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes08 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes09 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes10 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes11 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes12 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes13 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes14 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes15 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes16 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes17 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes18 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes19 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 54 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_planes_all : sliceLedger w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D5Packet0114_planes01, w150D5Packet0114_planes02, w150D5Packet0114_planes03, w150D5Packet0114_planes04, w150D5Packet0114_planes05, w150D5Packet0114_planes06, w150D5Packet0114_planes07, w150D5Packet0114_planes08, w150D5Packet0114_planes09, w150D5Packet0114_planes10, w150D5Packet0114_planes11, w150D5Packet0114_planes12, w150D5Packet0114_planes13, w150D5Packet0114_planes14, w150D5Packet0114_planes15, w150D5Packet0114_planes16, w150D5Packet0114_planes17, w150D5Packet0114_planes18, w150D5Packet0114_planes19] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_pairs01 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_pairs02 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_pairs03 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_pairs04 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_pairs05 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_pairs06 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_pairs07 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_pairs08 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_pairs09 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_pairs10 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_pairs11 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 40 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_pairs_all : sliceLedger (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D5Packet0114_pairs01, w150D5Packet0114_pairs02, w150D5Packet0114_pairs03, w150D5Packet0114_pairs04, w150D5Packet0114_pairs05, w150D5Packet0114_pairs06, w150D5Packet0114_pairs07, w150D5Packet0114_pairs08, w150D5Packet0114_pairs09, w150D5Packet0114_pairs10, w150D5Packet0114_pairs11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes01 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes02 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes03 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes04 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes05 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes06 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes07 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes08 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes09 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes10 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes11 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes12 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes13 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes14 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volumes_all : sliceLedger (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D5Packet0114_volumes01, w150D5Packet0114_volumes02, w150D5Packet0114_volumes03, w150D5Packet0114_volumes04, w150D5Packet0114_volumes05, w150D5Packet0114_volumes06, w150D5Packet0114_volumes07, w150D5Packet0114_volumes08, w150D5Packet0114_volumes09, w150D5Packet0114_volumes10, w150D5Packet0114_volumes11, w150D5Packet0114_volumes12, w150D5Packet0114_volumes13, w150D5Packet0114_volumes14] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0114 : List (ChamberPacket 4) := [w150D5Packet0114Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_checked : w150D5Packet0114.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D5Packet0114_misc w150D5Packet0114_vertices_all_standard w150D5Packet0114_planes_all w150D5Packet0114_pairs_all w150D5Packet0114_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0114_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0114) 96745881600000000 3083340288 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0115 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3664, 5040, 5296, 5424, 9376], 8⟩, [⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨11, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21168, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨15240, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨5340, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨17, by decide⟩],
    14134775254479530674266542114492857104028273698406843780199327395276128256⟩,
  ⟨⟨⟨![6138, 7326, 7968, 8184, 13584], 12⟩, [⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 3, 4], ![0, 7, 2, 3, 4], ![0, 5, 10, 11, 9], ![0, 5, 10, 8, 9], ![0, 5, 11, 9, 4], ![0, 5, 11, 6, 4], ![0, 5, 8, 9, 4], ![0, 5, 8, 3, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 5652⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 51336⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 46⟩], ⟨0, 82800⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 6972⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨40704, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨29484, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩], ⟨6972, 0⟩⟩, [6, 8, 9], [7, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 36300⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨86, 0⟩, ⟨0, 0⟩, ⟨245, 0⟩], ⟨269028, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 98⟩, ⟨0, 153⟩], ⟨0, 176028⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨200, 0⟩, ⟨188, 0⟩, ⟨102, 0⟩, ⟨347, 0⟩], ⟨521172, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [6, 7, 7, 8, 8], [7, 7, 8, 8], [9, 6, 6], [6, 6], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨29, by decide⟩],
    14134775254479530674266542114492857104025677549977424660362365108735705088⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0115_fast : w150D5Packet0115.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0115_checked : w150D5Packet0115.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0115_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0115_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0115) 96745881600000000 51938304 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0116 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6572, 7968, 8660, 8820, 14780], 13⟩, [⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 672, 676, 1136], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 7], ![0, 1, 3, 4, 7], ![0, 1, 5, 8, 7], ![0, 1, 5, 4, 7], ![0, 9, 1, 6, 7], ![0, 9, 1, 8, 7], ![0, 9, 10, 1, 8], ![0, 9, 3, 6, 7], ![0, 9, 3, 4, 7], ![0, 9, 11, 3, 4], ![0, 12, 11, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨3372, 0⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 147⟩, ⟨0, 159⟩, ⟨0, 98⟩, ⟨0, 147⟩], ⟨0, 337200⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6720⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4, 5], [12]⟩,
      ⟨⟨![⟨147, 0⟩, ⟨159, 0⟩, ⟨98, 0⟩, ⟨300, 0⟩], ⟨440628, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨0, 34476⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨34, 0⟩, ⟨0, 51⟩], ⟨0, 68952⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨1, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [6, 7, 8], [12]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 77124⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 34⟩, ⟨0, 51⟩], ⟨0, 111600⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 4740⟩⟩, [9, 10, 11], [12]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5], [6, 0, 0, 3, 3, 3, 4, 4, 4, 5], [0, 0, 3, 3, 3, 4, 4, 4, 5], [7, 3, 3, 3, 4, 4, 4, 5], [3, 3, 3, 4, 4, 4, 5], [8, 9, 10, 10, 10, 11], [9, 10, 10, 10, 11], [10, 10, 10, 11], [12, 13, 14], [13, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨7, by decide⟩],
    14134775254479530674266542114492857104025677549977575776089814738359287808⟩,
  ⟨⟨⟨![2296, 3292, 3308, 3388, 5716], 5⟩, [⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨8, by decide⟩],
    14134775254479530674266542114492857104025677549977576366385062147111518208⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0116_fast : w150D5Packet0116.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0116_checked : w150D5Packet0116.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0116_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0116_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0116) 96745881600000000 22265856 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0117 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7494, 8130, 10648, 11492, 19836], 16⟩, [⟨![456, 456, 672, 676, 1340], 1⟩, ⟨![456, 456, 668, 676, 1344], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![456, 596, 672, 676, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩, ⟨![526, 526, 672, 676, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![477, 477, 660, 786, 1200], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 456, 672, 786, 1230], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 9, 10], ![0, 7, 8, 11, 10], ![0, 7, 8, 6, 4], ![0, 7, 8, 12, 4], ![0, 7, 8, 12, 9], ![0, 7, 12, 13, 10], ![0, 7, 12, 9, 10], ![0, 14, 2, 3, 4], ![0, 14, 2, 5, 3], ![0, 14, 7, 5, 3], ![0, 14, 7, 3, 4], ![0, 14, 7, 12, 4], ![0, 14, 7, 12, 13], ![0, 14, 12, 13, 10], ![0, 14, 12, 9, 10], ![0, 14, 15, 9, 10]], [
      ⟨⟨![⟨18, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨7752, 0⟩⟩, [0, 11], [1, 12]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 18⟩], ⟨0, 19920⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨1, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩], ⟨65400, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨57, 0⟩], ⟨100572, 0⟩⟩, [0, 1, 2], [17, 18, 19]⟩,
      ⟨⟨![⟨108, 0⟩, ⟨3, 0⟩, ⟨703, 0⟩, ⟨108, 0⟩], ⟨596040, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨19, 0⟩, ⟨684, 0⟩, ⟨684, 0⟩], ⟨971280, 0⟩⟩, [3], [6, 7, 8]⟩,
      ⟨⟨![⟨209, 0⟩, ⟨0, 176⟩, ⟨209, 0⟩, ⟨447, 0⟩], ⟨457668, 0⟩⟩, [3], [9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 38⟩, ⟨0, 3⟩], ⟨0, 30300⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨3, 0⟩], ⟨0, 15396⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨66, 0⟩, ⟨0, 0⟩, ⟨418, 0⟩, ⟨0, 9⟩], ⟨304908, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩], ⟨0, 14136⟩⟩, [4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 418⟩, ⟨9, 0⟩], ⟨0, 304908⟩⟩, [4, 5], [9, 10]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨38, 0⟩, ⟨57, 0⟩], ⟨66804, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨0, 0⟩, ⟨1045, 0⟩, ⟨1083, 0⟩], ⟨1509588, 0⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨176, 0⟩, ⟨0, 209⟩, ⟨0, 209⟩, ⟨57, 0⟩], ⟨0, 116964⟩⟩, [6, 7, 8], [9, 10]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨0, 0⟩, ⟨1045, 0⟩, ⟨114, 0⟩], ⟨854544, 0⟩⟩, [7, 15], [8, 16]⟩,
      ⟨⟨![⟨0, 77⟩, ⟨143, 0⟩, ⟨418, 0⟩, ⟨0, 9⟩], ⟨304908, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨0, 0⟩, ⟨110, 0⟩, ⟨12, 0⟩], ⟨157272, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨17, 0⟩, ⟨220, 0⟩, ⟨24, 0⟩], ⟨182760, 0⟩⟩, [11, 12], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩], ⟨41016, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨165, 0⟩, ⟨2090, 0⟩, ⟨228, 0⟩], ⟨1709088, 0⟩⟩, [13], [14, 15, 16]⟩,
      ⟨⟨![⟨337, 0⟩, ⟨323, 0⟩, ⟨4180, 0⟩, ⟨456, 0⟩], ⟨3418176, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨3960, 0⟩, ⟨2805, 0⟩, ⟨42845, 0⟩, ⟨4674, 0⟩], ⟨35036304, 0⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩], ⟨20952, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 22⟩, ⟨55, 0⟩, ⟨6, 0⟩], ⟨20952, 0⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4], [5, 5, 6, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9], [10, 11, 11, 11, 12, 12, 8, 8, 8, 8, 8, 8, 9, 9, 9], [11, 11, 11, 12, 12, 8, 8, 8, 8, 8, 8, 9, 9, 9], [13, 14, 15, 15, 8, 8, 8, 8, 8, 8, 9, 9, 9], [16, 15, 15, 8, 8, 8, 8, 8, 8, 9, 9, 9], [15, 15, 8, 8, 8, 8, 8, 8, 9, 9, 9], [17, 8, 8, 8, 8, 8, 8, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 9, 9], [0, 18, 19, 19, 19, 20, 20, 20], [18, 19, 19, 19, 20, 20, 20], [21, 21, 21, 20, 20, 20], [22, 23, 20, 20, 20], [16, 20, 20, 20], [20, 20, 20], [24, 25], [25], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨28, by decide⟩],
    14134775254479530674266542114492846214992532228376012361916642169941131264⟩,
  ⟨⟨⟨![3664, 4248, 5296, 5424, 10168], 8⟩, [⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 456, 668, 676, 1344], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 2], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 19⟩, ⟨0, 1⟩], ⟨0, 14280⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 1⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 26448⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨0, by decide⟩],
    14134775254479530674266542114492846214992532228376012952211889578693361664⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0117_fast : w150D5Packet0117.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0117_checked : w150D5Packet0117.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0117_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0117_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0117) 96745881600000000 1767899136 = true := by decide +kernel

end Goldbach.DS7.Finite

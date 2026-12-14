import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data013

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data026 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0067 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6309, 7200, 7470, 9936, 12285], 12⟩, [⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩, ⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 8], ![0, 5, 6, 8, 9], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 4, 9], ![0, 10, 1, 2, 4], ![0, 10, 5, 8, 9], ![0, 10, 5, 4, 9], ![0, 10, 5, 2, 4], ![0, 10, 11, 1, 2], ![0, 10, 11, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 32⟩], ⟨0, 50232⟩⟩, [0, 6], [1, 2, 3, 4, 5, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 24804⟩⟩, [0], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 20256⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨18642, 0⟩⟩, [1, 2, 7], [3, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩], ⟨13362, 0⟩⟩, [1, 2, 7], [4, 5, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 6396⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 64⟩, ⟨0, 259⟩, ⟨0, 272⟩], ⟨0, 426972⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 327⟩, ⟨0, 319⟩, ⟨0, 340⟩], ⟨0, 848640⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩], ⟨24330, 0⟩⟩, [6], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27222, 0⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨64, 0⟩, ⟨259, 0⟩, ⟨272, 0⟩], ⟨426972, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 4, 4, 5, 5, 5, 5, 5, 5], [3, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 5, 5, 5, 5, 5, 5], [7, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 0, 0, 8, 8], [4, 3, 9, 9], [10, 9, 9], [9, 9], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨24, by decide⟩],
    14134775254479536951368254117147488979582858318871502252261853054449483776⟩,
  ⟨⟨⟨![9435, 9762, 10248, 13980, 17775], 17⟩, [⟨![600, 600, 600, 786, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![562, 562, 562, 900, 1014], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩, ⟨![566, 566, 566, 786, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 4, 6], ![0, 1, 5, 7, 6], ![0, 1, 5, 8, 7], ![0, 9, 2, 3, 4], ![0, 9, 10, 2, 4], ![0, 11, 12, 13, 14], ![0, 15, 1, 2, 4], ![0, 15, 1, 4, 6], ![0, 15, 1, 7, 6], ![0, 15, 10, 2, 4], ![0, 15, 10, 4, 6], ![0, 15, 10, 12, 6], ![0, 15, 10, 12, 14], ![0, 15, 12, 13, 14], ![0, 16, 1, 8, 7], ![0, 16, 15, 1, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨214, 0⟩, ⟨109, 0⟩, ⟨102, 0⟩], ⟨273972, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 3⟩], ⟨2442, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 12⟩], ⟨0, 32232⟩⟩, [0, 1, 2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 24⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨0, 51864⟩⟩, [0, 1, 2, 3, 4], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 3, 4, 5, 16], [6, 8, 9, 10, 11, 12, 13, 14, 15, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 3⟩, ⟨0, 10⟩], ⟨0, 15660⟩⟩, [0, 1, 2, 3, 4], [16, 17]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 327⟩, ⟨0, 319⟩, ⟨0, 340⟩], ⟨0, 848640⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 17⟩], ⟨0, 13362⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨9, 0⟩, ⟨17, 0⟩, ⟨0, 4⟩], ⟨20256, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 36⟩], ⟨0, 62496⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 33804⟩⟩, [5, 6], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 10⟩], ⟨3540, 0⟩⟩, [5, 6], [16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨15804, 0⟩⟩, [7], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨27, 0⟩, ⟨10, 0⟩], ⟨36060, 0⟩⟩, [7], [16, 17]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨61, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨10200, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨20400, 0⟩⟩, [8], [10]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 323⟩, ⟨0, 266⟩, ⟨0, 210⟩], ⟨0, 552660⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 43⟩, ⟨0, 42⟩, ⟨0, 34⟩], ⟨0, 87924⟩⟩, [8, 9, 10], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 261⟩, ⟨0, 238⟩, ⟨0, 238⟩], ⟨0, 533868⟩⟩, [8, 9, 10], [15]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨10200, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15], [16, 17]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨43, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩], ⟨61200, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 57⟩, ⟨0, 266⟩, ⟨0, 238⟩], ⟨0, 574668⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 95⟩, ⟨0, 95⟩, ⟨0, 133⟩, ⟨0, 224⟩], ⟨0, 369864⟩⟩, [11], [15]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 817⟩, ⟨0, 798⟩, ⟨0, 714⟩], ⟨0, 1724004⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 99⟩, ⟨0, 281⟩, ⟨0, 266⟩, ⟨0, 238⟩], ⟨0, 574668⟩⟩, [12], [14]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 131⟩, ⟨0, 56⟩, ⟨0, 238⟩], ⟨0, 268668⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨969, 0⟩, ⟨0, 2489⟩, ⟨0, 1064⟩, ⟨0, 952⟩], ⟨0, 2298672⟩⟩, [13], [14]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5], [6, 7, 7, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5], [7, 7, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5], [8, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5], [2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5], [4, 9, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11], [9, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11], [12, 12, 12, 12, 12, 12, 12, 12, 13, 13], [14, 15, 16, 17, 17, 17, 18, 19, 19], [20, 16, 17, 17, 17, 18, 19, 19], [16, 17, 17, 17, 18, 19, 19], [21, 21, 21, 22, 19, 19], [23, 24, 25, 19, 19], [26, 25, 19, 19], [25, 19, 19], [19, 19], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨8, by decide⟩],
    14134775254479536951368254117147488979582858318871502270690582729649553408⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0067_fast : w150D5Packet0067.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0067_checked : w150D5Packet0067.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0067_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0067_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0067) 96745881600000000 3887771904 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0068 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4016, 4208, 4592, 7008, 8976], 8⟩, [⟨![528, 528, 528, 900, 1116], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![524, 524, 524, 900, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 6], ![0, 1, 5, 2, 3], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 42228⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 5⟩], ⟨0, 13476⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨18, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨42228, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨12, by decide⟩],
    14134775254479536951368254117147445423442499362207548311928548681156919296⟩,
  ⟨⟨⟨![6780, 7728, 8472, 11724, 15696], 14⟩, [⟨![456, 621, 621, 786, 1116], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩, ⟨![456, 615, 615, 786, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![456, 564, 564, 900, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 3, 5, 6], ![0, 7, 1, 2, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 2, 4], ![0, 10, 1, 2, 5], ![0, 10, 1, 5, 6], ![0, 10, 11, 2, 5], ![0, 12, 13, 3, 4], ![0, 12, 13, 9, 4], ![0, 12, 2, 3, 4], ![0, 12, 2, 3, 5], ![0, 12, 11, 2, 5], ![0, 12, 8, 9, 4], ![0, 12, 8, 2, 4]], [
      ⟨⟨![⟨315, 0⟩, ⟨323, 0⟩, ⟨323, 0⟩, ⟨357, 0⟩], ⟨825408, 0⟩⟩, [0, 11], [1, 12]⟩,
      ⟨⟨![⟨315, 0⟩, ⟨344, 0⟩, ⟨302, 0⟩, ⟨357, 0⟩], ⟨825408, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 21⟩], ⟨0, 49680⟩⟩, [0, 1, 2, 11, 12], [3, 4, 5, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨21, 0⟩], ⟨40104, 0⟩⟩, [0, 1, 2, 11, 12], [6, 7, 8, 13]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨13, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨61380, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 19⟩, ⟨19, 0⟩, ⟨0, 34⟩], ⟨0, 24900⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨21, 0⟩], ⟨48768, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨36600, 0⟩⟩, [3, 4, 5], [9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨12450, 0⟩⟩, [4, 14], [5, 15]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨6840, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨35388, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨0, 0⟩, ⟨38, 0⟩, ⟨0, 13⟩], ⟨30708, 0⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3270⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 30690⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨13, 0⟩], ⟨0, 30708⟩⟩, [9, 10], [13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 36600⟩⟩, [9, 10], [14, 15]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 21⟩], ⟨0, 48768⟩⟩, [13], [14, 15]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [8, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [9, 10, 11, 11, 11, 11, 11, 11, 11], [10, 11, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11, 11], [12, 13, 13, 14, 15, 15], [13, 13, 14, 15, 15], [0, 3, 2, 2], [3, 2, 2], [16, 16], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨6, by decide⟩],
    14134775254479536951368254117147445423442498728382248197813847932805316608⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0068_fast : w150D5Packet0068.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0068_checked : w150D5Packet0068.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0068_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0068_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0068) 96745881600000000 2767841280 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0069 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7098, 7422, 8688, 11496, 15696], 14⟩, [⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 7], ![0, 1, 5, 8, 7], ![0, 1, 3, 6, 7], ![0, 1, 3, 9, 6], ![0, 1, 3, 8, 7], ![0, 1, 3, 8, 4], ![0, 10, 2, 3, 4], ![0, 11, 3, 6, 7], ![0, 11, 3, 9, 6], ![0, 11, 12, 6, 7], ![0, 13, 5, 6, 7], ![0, 13, 5, 8, 7], ![0, 13, 12, 6, 7]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨9504, 0⟩⟩, [0, 7], [1, 2, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 21⟩], ⟨0, 48768⟩⟩, [0, 7], [3, 4, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 38⟩, ⟨0, 21⟩], ⟨0, 61308⟩⟩, [0], [5, 6]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨0, 0⟩, ⟨38, 0⟩, ⟨21, 0⟩], ⟨61308, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 47448⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3270, 0⟩⟩, [1, 11], [2, 12]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 34368⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 26226⟩⟩, [1, 2], [5, 6]⟩,
      ⟨⟨![⟨0, 285⟩, ⟨0, 285⟩, ⟨0, 247⟩, ⟨0, 315⟩], ⟨0, 706440⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨21, 0⟩], ⟨47448, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨323, 0⟩, ⟨331, 0⟩, ⟨357, 0⟩], ⟨834336, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 34⟩], ⟨0, 29364⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨34368, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 6540⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 3, 4, 4, 4, 5, 5, 5], [6, 7, 7, 8, 8, 3, 4, 4, 4, 5, 5, 5], [7, 7, 8, 8, 3, 4, 4, 4, 5, 5, 5], [9, 10, 10, 3, 4, 4, 4, 5, 5, 5], [10, 10, 3, 4, 4, 4, 5, 5, 5], [11, 3, 4, 4, 4, 5, 5, 5], [3, 4, 4, 4, 5, 5, 5], [1, 1, 1, 0, 0, 0], [12, 13, 14, 14, 14], [13, 14, 14, 14], [14, 14, 14], [6, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨20, by decide⟩],
    14134775254479536951368254117147445423442488587177446371978635959179673600⟩,
  ⟨⟨⟨![4440, 4512, 4548, 6324, 8976], 8⟩, [⟨![566, 566, 566, 786, 1116], 1⟩, ⟨![562, 562, 562, 786, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨6540, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3270, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3270, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨24, by decide⟩],
    14134775254479536951368254117147445423439892438748178958164370711015063552⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0069_fast : w150D5Packet0069.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0069_checked : w150D5Packet0069.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0069_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0069_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0069) 96745881600000000 987614208 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0070 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7478, 7820, 8705, 12414, 17583], 15⟩, [⟨![538, 538, 538, 786, 1200], 1⟩, ⟨![524, 524, 524, 900, 1128], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![456, 558, 558, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![524, 524, 524, 828, 1200], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 2, 6, 5], ![0, 1, 4, 5, 7], ![0, 1, 6, 5, 7], ![0, 1, 6, 8, 7], ![0, 9, 1, 2, 3], ![0, 9, 2, 3, 4], ![0, 9, 2, 4, 5], ![0, 9, 2, 6, 5], ![0, 9, 10, 11, 12], ![0, 9, 10, 13, 12], ![0, 9, 13, 6, 5], ![0, 9, 13, 12, 5], ![0, 9, 11, 4, 5], ![0, 9, 11, 12, 5], ![0, 14, 4, 5, 7], ![0, 14, 11, 4, 5], ![0, 14, 11, 12, 5]], [
      ⟨⟨![⟨0, 323⟩, ⟨0, 316⟩, ⟨0, 330⟩, ⟨0, 119⟩], ⟨0, 614856⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 281⟩, ⟨0, 365⟩, ⟨0, 119⟩], ⟨0, 614856⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 190⟩, ⟨0, 449⟩, ⟨0, 330⟩, ⟨0, 119⟩], ⟨0, 614856⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 239⟩, ⟨0, 365⟩, ⟨0, 365⟩, ⟨0, 119⟩], ⟨0, 614856⟩⟩, [0, 1, 2], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨7, 0⟩], ⟨36168, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨54876, 0⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨31, 0⟩, ⟨0, 21⟩], ⟨10932, 0⟩⟩, [0, 1, 2, 3, 4, 5], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 13⟩, ⟨0, 25⟩, ⟨0, 7⟩], ⟨0, 36168⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 319⟩, ⟨0, 319⟩, ⟨0, 445⟩, ⟨0, 133⟩], ⟨0, 687192⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 4541⟩, ⟨0, 6305⟩, ⟨0, 7565⟩, ⟨0, 2261⟩], ⟨0, 11682264⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 5⟩], ⟨0, 2316⟩⟩, [6], [7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 31⟩, ⟨0, 67⟩], ⟨0, 141432⟩⟩, [6], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨73, 0⟩, ⟨63, 0⟩, ⟨0, 85⟩], ⟨0, 39372⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨98, 0⟩, ⟨38, 0⟩, ⟨0, 85⟩], ⟨0, 39372⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 170⟩], ⟨0, 78744⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨38, 0⟩, ⟨38, 0⟩, ⟨0, 85⟩], ⟨0, 39372⟩⟩, [7, 8, 9], [12, 13]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 22⟩, ⟨63, 0⟩, ⟨0, 85⟩], ⟨0, 39372⟩⟩, [7, 8, 9], [14, 15]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 51⟩, ⟨0, 31⟩, ⟨0, 20⟩], ⟨0, 70596⟩⟩, [7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨58, 0⟩, ⟨0, 2⟩, ⟨0, 35⟩], ⟨0, 16212⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨17, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨5, 0⟩], ⟨2316, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 51⟩, ⟨0, 31⟩, ⟨170, 0⟩], ⟨78744, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 5⟩], ⟨0, 2316⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 58⟩, ⟨2, 0⟩, ⟨35, 0⟩], ⟨16212, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 113⟩, ⟨184, 0⟩, ⟨31, 0⟩, ⟨0, 170⟩], ⟨0, 78744⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨7, 0⟩], ⟨32940, 0⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩], ⟨0, 7860⟩⟩, [17], [18]⟩]⟩,
    [[0, 1, 2, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [7, 2, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [2, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [8, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [9, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 13, 14, 14, 15, 15, 16, 16, 17, 17, 17], [18, 14, 14, 15, 15, 16, 16, 17, 17, 17], [14, 14, 15, 15, 16, 16, 17, 17, 17], [19, 20, 20, 21, 21, 17, 17, 17], [20, 20, 21, 21, 17, 17, 17], [22, 23, 23, 17, 17, 17], [23, 23, 17, 17, 17], [24, 17, 17, 17], [17, 17, 17], [25, 25], [26], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨15, by decide⟩],
    14134775254479536951368254117147423645371016422145886655953673047991386112⟩,
  ⟨⟨⟨![5682, 6012, 6894, 10488, 14124], 12⟩, [⟨![456, 456, 588, 900, 1200], 1⟩, ⟨![456, 456, 600, 888, 1200], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![524, 524, 524, 900, 1128], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 558, 558, 828, 1200], 1⟩, ⟨![524, 524, 524, 828, 1200], 1⟩, ⟨![456, 522, 522, 900, 1200], 1⟩, ⟨![500, 500, 500, 900, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 2], ![0, 5, 6, 2, 3], ![0, 5, 6, 8, 3], ![0, 5, 2, 3, 4], ![0, 5, 8, 3, 4], ![0, 5, 8, 9, 4], ![0, 10, 5, 6, 8], ![0, 10, 5, 8, 9], ![0, 10, 11, 5, 9]], [
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨12372, 0⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨12, 0⟩, ⟨0, 1⟩, ⟨11, 0⟩], ⟨19800, 0⟩⟩, [0], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 102⟩], ⟨0, 109092⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32592⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨103, 0⟩, ⟨0, 119⟩, ⟨0, 17⟩, ⟨0, 102⟩], ⟨0, 109092⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32592⟩⟩, [1, 2, 3, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17292⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 7⟩], ⟨0, 23592⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 34⟩, ⟨0, 19⟩], ⟨0, 51684⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 146⟩, ⟨0, 398⟩, ⟨0, 578⟩, ⟨0, 323⟩], ⟨0, 878628⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17292⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1], [2, 3, 4, 5, 5, 6, 6, 6], [7, 4, 5, 5, 6, 6, 6], [4, 5, 5, 6, 6, 6], [8, 8, 6, 6, 6], [9, 6, 6, 6], [6, 6, 6], [5, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨25, by decide⟩],
    14134775254479536951368254117147423645371016441952927284519757446360596480⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0070_fast : w150D5Packet0070.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0070_checked : w150D5Packet0070.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0070_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0070_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0070) 96745881600000000 8439186528 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0071 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3864, 3942, 4947, 6516, 9531], 8⟩, [⟨![498, 498, 618, 786, 1200], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨3, 0⟩, ⟨7, 0⟩], ⟨17316, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨7, 0⟩], ⟨32940, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩], ⟨0, 7860⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨29, by decide⟩],
    14134775254479536951368254117147423645371016422146037771681122677614968832⟩,
  ⟨⟨⟨![2310, 2370, 3120, 4260, 5940], 5⟩, [⟨![456, 456, 600, 888, 1200], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨30, by decide⟩],
    14134775254479536951368254117147423645371016441953078400247207075984179200⟩,
  ⟨⟨⟨![7725, 8691, 9603, 13002, 18579], 16⟩, [⟨![456, 615, 615, 786, 1128], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![456, 579, 579, 786, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩, ⟨![456, 558, 558, 828, 1200], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 6], ![0, 1, 3, 4, 6], ![0, 7, 1, 5, 6], ![0, 7, 8, 5, 6], ![0, 7, 8, 9, 5], ![0, 10, 11, 3, 4], ![0, 10, 11, 12, 4], ![0, 10, 11, 13, 12], ![0, 10, 2, 3, 4], ![0, 10, 14, 13, 12], ![0, 15, 11, 3, 4], ![0, 15, 11, 12, 4], ![0, 15, 11, 13, 12], ![0, 15, 3, 5, 6], ![0, 15, 3, 4, 6], ![0, 15, 12, 4, 6], ![0, 15, 12, 8, 6], ![0, 15, 8, 5, 6], ![0, 15, 8, 9, 5]], [
      ⟨⟨![⟨142, 0⟩, ⟨85, 0⟩, ⟨0, 323⟩, ⟨275, 0⟩], ⟨134532, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 19⟩, ⟨5, 0⟩], ⟨0, 2400⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩], ⟨48204, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [0, 1, 2, 3], [4, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 85⟩, ⟨323, 0⟩, ⟨0, 275⟩], ⟨0, 108540⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨20928, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨19, 0⟩], ⟨32208, 0⟩⟩, [3, 4, 5], [11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨51600, 0⟩⟩, [6, 11], [7, 12]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨50688, 0⟩⟩, [6, 11], [8, 13]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 53172⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨29574, 0⟩⟩, [6, 7, 8], [10]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 15⟩, ⟨0, 53⟩, ⟨0, 0⟩], ⟨0, 59148⟩⟩, [6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨42936, 0⟩⟩, [7, 12], [8, 13]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨48204, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 50688⟩⟩, [11, 12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 15⟩, ⟨0, 53⟩, ⟨0, 34⟩], ⟨0, 85872⟩⟩, [11, 12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨0, 11⟩, ⟨0, 23⟩, ⟨0, 17⟩], ⟨0, 47496⟩⟩, [11, 12, 13], [18, 19]⟩,
      ⟨⟨![⟨309, 0⟩, ⟨112, 0⟩, ⟨126, 0⟩, ⟨119, 0⟩], ⟨380808, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨912, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 7⟩], ⟨0, 17304⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨0, 133⟩, ⟨0, 24⟩, ⟨0, 214⟩, ⟨0, 119⟩], ⟨0, 300552⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 22776⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 7⟩], ⟨0, 22776⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 9, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [14, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12], [8, 9, 15, 15, 16, 16, 17, 17], [13, 15, 15, 16, 16, 17, 17], [15, 15, 16, 16, 17, 17], [18, 19, 19, 20, 20], [19, 19, 20, 20], [21, 22, 22], [22, 22], [23], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨1, by decide⟩],
    14134775254479536951368254117147423645371015788320586541838972299639783424⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0071_fast : w150D5Packet0071.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0071_checked : w150D5Packet0071.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0071_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0071_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0071) 96745881600000000 7252807392 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0072 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4239, 4563, 5667, 7260, 10671], 9⟩, [⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨7, 0⟩], ⟨32940, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨7, 0⟩], ⟨31572, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 7⟩], ⟨0, 23760⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨9180, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 17⟩], ⟨0, 31620⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨7, by decide⟩],
    14134775254479536951368254117147423645371015788320737657566421929263366144⟩,
  ⟨⟨⟨![5571, 5811, 6825, 8874, 12519], 11⟩, [⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 8], ![0, 9, 2, 3, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 6, 8], ![0, 9, 10, 8, 4], ![0, 9, 6, 7, 8]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨29232, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨0, 4⟩, ⟨19, 0⟩], ⟨29736, 0⟩⟩, [0], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 19⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [1], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩], ⟨28164, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩], ⟨29484, 0⟩⟩, [2], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩], ⟨28164, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨19, 0⟩, ⟨30, 0⟩, ⟨34, 0⟩], ⟨81408, 0⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 40704⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2], [3, 3, 3, 4], [5, 6, 7], [8, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨14, by decide⟩],
    14134775254479536951368254117147423645371005647115784716003760326014140416⟩,
  ⟨⟨⟨![3813, 3957, 5187, 6432, 9411], 8⟩, [⟨![477, 477, 660, 786, 1200], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 27⟩, ⟨0, 7⟩, ⟨0, 20⟩, ⟨0, 7⟩], ⟨0, 34920⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 7⟩, ⟨0, 20⟩, ⟨0, 17⟩], ⟨0, 42780⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 20⟩, ⟨0, 17⟩], ⟨0, 42780⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨18, by decide⟩],
    14134775254479536951368254117147423645371005647115935831731209955637723136⟩,
  ⟨⟨⟨![2782, 2806, 2818, 3942, 5652], 5⟩, [⟨![562, 562, 562, 786, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨19, by decide⟩],
    14134775254479536951368254117147423645368409498686517302189495077849530368⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0072_fast : w150D5Packet0072.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0072_checked : w150D5Packet0072.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0072_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0072_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0072) 96745881600000000 2860920000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0073 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5450, 5792, 6218, 8814, 13326], 11⟩, [⟨![538, 538, 538, 786, 1200], 1⟩, ⟨![456, 558, 558, 828, 1200], 1⟩, ⟨![524, 524, 524, 828, 1200], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![524, 524, 524, 786, 1242], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 5, 3], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 8, 9, 6, 7], ![0, 8, 1, 6, 7], ![0, 10, 6, 3, 4], ![0, 10, 6, 7, 4], ![0, 10, 9, 6, 7]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 3⟩, ⟨0, 31⟩, ⟨0, 17⟩], ⟨0, 40800⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 13362⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨317, 0⟩, ⟨527, 0⟩, ⟨0, 357⟩], ⟨185844, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨54876, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨31, 0⟩, ⟨0, 21⟩], ⟨10932, 0⟩⟩, [0, 1, 2, 3, 4], [7, 8, 9]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨31, 0⟩, ⟨0, 0⟩], ⟨27438, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨190, 0⟩, ⟨337, 0⟩, ⟨442, 0⟩, ⟨0, 0⟩], ⟨521322, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 51⟩, ⟨0, 31⟩, ⟨0, 20⟩], ⟨0, 70596⟩⟩, [5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨40800, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨7, 0⟩], ⟨32940, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 4, 4], [1, 2, 2, 3, 3, 4, 4, 4], [5, 5, 3, 3, 4, 4, 4], [6, 3, 3, 4, 4, 4], [3, 3, 4, 4, 4], [7, 8, 8, 8], [8, 8, 8], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨29, by decide⟩],
    14134775254479536951368254117147412756335274952115055827966235231408619520⟩,
  ⟨⟨⟨![6696, 7026, 7551, 11832, 17295], 14⟩, [⟨![456, 456, 456, 900, 1332], 1⟩, ⟨![507, 507, 507, 786, 1293], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![524, 524, 524, 786, 1242], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩, ⟨![456, 456, 456, 888, 1344], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![456, 456, 600, 888, 1200], 1⟩, ⟨![456, 558, 558, 828, 1200], 1⟩, ⟨![524, 524, 524, 828, 1200], 1⟩, ⟨![456, 456, 588, 900, 1200], 1⟩, ⟨![456, 522, 522, 900, 1200], 1⟩, ⟨![500, 500, 500, 900, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 2, 6, 7], ![0, 5, 2, 4, 7], ![0, 5, 8, 6, 7], ![0, 9, 2, 3, 4], ![0, 9, 2, 6, 7], ![0, 9, 2, 4, 7], ![0, 9, 10, 3, 4], ![0, 9, 10, 4, 7], ![0, 11, 9, 6, 7], ![0, 11, 9, 10, 7], ![0, 11, 8, 6, 7], ![0, 11, 12, 9, 10], ![0, 11, 12, 13, 10]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 32628⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨34, 0⟩], ⟨56592, 0⟩⟩, [0], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨41, 0⟩], ⟨62892, 0⟩⟩, [0], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [1, 5], [2, 3, 6, 7]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 24⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨0, 14136⟩⟩, [1], [4]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨18, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩], ⟨32172, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨12, 0⟩, ⟨1, 0⟩, ⟨12, 0⟩], ⟨22200, 0⟩⟩, [1, 2, 3, 4], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨8664, 0⟩⟩, [2, 6], [3, 7]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨0, 8664⟩⟩, [2, 3], [4]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨5, 0⟩, ⟨19, 0⟩, ⟨34, 0⟩], ⟨56592, 0⟩⟩, [5], [8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨17, 0⟩], ⟨23508, 0⟩⟩, [5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨11, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩], ⟨32172, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 8⟩, ⟨20, 0⟩, ⟨17, 0⟩], ⟨23508, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨144, 0⟩, ⟨60, 0⟩, ⟨0, 0⟩, ⟨85, 0⟩], ⟨169524, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 9972⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨23508, 0⟩⟩, [10, 11], [13, 14]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩], ⟨22200, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨23508, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [3, 3, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6], [7, 8, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6], [8, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 6, 6, 6, 6, 6], [3, 3, 9, 9, 10, 10, 10, 10, 10], [7, 11, 11, 10, 10, 10, 10, 10], [11, 11, 10, 10, 10, 10, 10], [12, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10], [13, 14, 15, 15], [14, 15, 15], [16, 16], [17], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨9, by decide⟩],
    14134775254479536951368254117147412756335274971922096456532319629777829888⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0073_fast : w150D5Packet0073.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0073_checked : w150D5Packet0073.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0073_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0073_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0073) 96745881600000000 6562049760 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0074 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4320, 4500, 5454, 7200, 10926], 9⟩, [⟨![498, 498, 618, 786, 1200], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 5⟩], ⟨0, 11742⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨14, 0⟩, ⟨10, 0⟩], ⟨23484, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨3, 0⟩, ⟨7, 0⟩], ⟨17316, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 24⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 40800⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨7, 0⟩], ⟨32940, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨15, by decide⟩],
    14134775254479536951368254117147412756335274952115206943693684861032202240⟩,
  ⟨⟨⟨![4692, 4854, 5757, 8190, 12507], 10⟩, [⟨![456, 456, 558, 786, 1344], 1⟩, ⟨![456, 456, 600, 888, 1200], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![456, 456, 456, 888, 1344], 1⟩, ⟨![507, 507, 507, 786, 1293], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 7, 8], ![0, 5, 7, 3, 4], ![0, 5, 7, 8, 4], ![0, 9, 2, 3, 4], ![0, 9, 7, 3, 4], ![0, 9, 7, 8, 4]], [
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 17⟩, ⟨7, 0⟩], ⟨2400, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 17⟩], ⟨0, 3072⟩⟩, [0], [5, 6, 7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 16464⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 336⟩⟩, [1], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 228⟩⟩, [1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1344, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 336⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩], ⟨0, 1476⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 738⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1], [2, 3, 3, 4, 4, 4], [5, 5, 4, 4, 4], [6, 4, 4, 4], [4, 4, 4], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨1, by decide⟩],
    14134775254479536951368254117147412756335274971922247572259769259401412608⟩,
  ⟨⟨⟨![2331, 2484, 2586, 4032, 6567], 5⟩, [⟨![456, 507, 507, 786, 1344], 1⟩, ⟨![456, 456, 558, 786, 1344], 1⟩, ⟨![456, 456, 456, 888, 1344], 1⟩, ⟨![507, 507, 507, 786, 1293], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨2, by decide⟩],
    14134775254479536951368254117147412756335274971922248162555016668153643008⟩,
  ⟨⟨⟨![3276, 3843, 4053, 5586, 8442], 7⟩, [⟨![456, 579, 579, 786, 1200], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩, ⟨![456, 558, 558, 828, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨5, by decide⟩],
    14134775254479536951368254117147412756335274318289755713851534483057016832⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0074_fast : w150D5Packet0074.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0074_checked : w150D5Packet0074.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0074_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0074_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0074) 96745881600000000 5721425280 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0075 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3732, 4056, 4956, 6372, 9684], 8⟩, [⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 7⟩], ⟨0, 23760⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨10, 0⟩], ⟨17040, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨9180, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨9, by decide⟩],
    14134775254479536951368254117147412756335274318289906829578984112680599552⟩,
  ⟨⟨⟨![3731, 3830, 4028, 6486, 10725], 8⟩, [⟨![456, 456, 552, 786, 1350], 1⟩, ⟨![456, 456, 558, 786, 1344], 1⟩, ⟨![456, 456, 456, 888, 1344], 1⟩, ⟨![456, 507, 507, 786, 1344], 1⟩, ⟨![507, 507, 507, 786, 1293], 1⟩, ⟨![456, 456, 456, 882, 1350], 1⟩, ⟨![456, 504, 504, 786, 1350], 1⟩, ⟨![488, 488, 488, 786, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 16⟩], ⟨0, 28800⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29586⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29586⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨13, by decide⟩],
    14134775254479536951368254117147412756335274971922248199439497616318005248⟩,
  ⟨⟨⟨![2343, 2385, 3258, 3972, 6042], 5⟩, [⟨![477, 477, 660, 786, 1200], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨14, by decide⟩],
    14134775254479536951368254117147412756335264177085105003743772139054956544⟩,
  ⟨⟨⟨![3706, 3793, 3967, 6462, 10872], 8⟩, [⟨![456, 456, 552, 786, 1350], 1⟩, ⟨![456, 456, 534, 786, 1368], 1⟩, ⟨![456, 456, 456, 864, 1368], 1⟩, ⟨![456, 495, 495, 786, 1368], 1⟩, ⟨![482, 482, 482, 786, 1368], 1⟩, ⟨![456, 456, 456, 882, 1350], 1⟩, ⟨![456, 504, 504, 786, 1350], 1⟩, ⟨![488, 488, 488, 786, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨16, 0⟩], ⟨35712, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨33354, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨33354, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨18, by decide⟩],
    14134775254479536951368254117147407311817404236906832785445778708026621952⟩,
  ⟨⟨⟨![2306, 2345, 2423, 4008, 6918], 5⟩, [⟨![456, 456, 456, 786, 1446], 1⟩, ⟨![456, 456, 534, 786, 1368], 1⟩, ⟨![456, 456, 456, 864, 1368], 1⟩, ⟨![456, 495, 495, 786, 1368], 1⟩, ⟨![482, 482, 482, 786, 1368], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨19, by decide⟩],
    14134775254479536951368254117147404589558468869399125078448919253880930304⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0075_fast : w150D5Packet0075.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0075_checked : w150D5Packet0075.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0075_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0075_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0075) 96745881600000000 1113546528 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0076 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4884, 5460, 5748, 8136, 8172], 9⟩, [⟨![600, 600, 600, 900, 900], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![596, 596, 596, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![592, 592, 592, 912, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 3, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨15300, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩], ⟨14100, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨7, 0⟩, ⟨9, 0⟩, ⟨16, 0⟩], ⟨28800, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨14, 0⟩, ⟨18, 0⟩, ⟨15, 0⟩], ⟨42300, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨25, by decide⟩],
    14134775254479536951368242425134651669217307970132704540685702609252646912⟩,
  ⟨⟨⟨![3840, 4800, 4992, 7248, 7920], 8⟩, [⟨![456, 615, 615, 900, 1014], 1⟩, ⟨![456, 609, 609, 912, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 660, 660, 900, 924], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 4, 7]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨0, 9216⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 9216⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 14388⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨29, by decide⟩],
    14134775254479536951368242425134477444648050739273556385546675561441525760⟩,
  ⟨⟨⟨![5100, 5676, 6408, 9060, 9756], 10⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![558, 558, 660, 900, 924], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 6], ![0, 1, 2, 3, 6], ![0, 7, 1, 3, 4], ![0, 7, 1, 3, 6], ![0, 7, 8, 1, 6], ![0, 9, 2, 3, 4], ![0, 9, 7, 3, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 20472⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩], ⟨21792, 0⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩], ⟨25644, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10128⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10128⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨11448, 0⟩⟩, [3, 4, 5], [6, 7]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 5, 6, 6], [5, 6, 6], [6, 6], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0053 w150MassD5Chunk0053_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨3, by decide⟩],
    14134775254479536951368242425134477444648040598068754264564684308369899520⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0076_fast : w150D5Packet0076.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0076_checked : w150D5Packet0076.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0076_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0076_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0076) 96745881600000000 2173879296 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0077 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4422, 5340, 5658, 8136, 8844], 9⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![456, 660, 660, 900, 924], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 2, 6, 5], ![0, 7, 1, 3, 4], ![0, 7, 1, 3, 5], ![0, 7, 8, 1, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18060, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 28188⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨12888, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 33360⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨9, by decide⟩],
    14134775254479536951368242425134477444648040598068754559711463587815882752⟩,
  ⟨⟨⟨![4356, 4752, 4950, 7248, 7494], 8⟩, [⟨![592, 592, 592, 912, 912], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![564, 564, 564, 900, 1008], 1⟩, ⟨![596, 596, 596, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 4, 6], ![0, 1, 5, 3, 4], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩], ⟨0, 7296⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 9216⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨16, 0⟩], ⟨14592, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨13, by decide⟩],
    14134775254479536951368242425134477444645444449639411292886697543928381440⟩,
  ⟨⟨⟨![4752, 5328, 5652, 8136, 8532], 9⟩, [⟨![558, 558, 660, 900, 924], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![564, 564, 564, 900, 1008], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 5, 3], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 3], ![0, 7, 8, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨16620, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨16620, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 34476⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 33156⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨19, by decide⟩],
    14134775254479536951368242425134477444645444449639486850750419060205289472⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0077_fast : w150D5Packet0077.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0077_checked : w150D5Packet0077.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0077_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0077_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0077) 96745881600000000 1120490496 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0078 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4632, 5442, 5466, 8124, 8736], 9⟩, [⟨![456, 660, 660, 900, 924], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![564, 564, 564, 900, 1008], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 3, 6], ![0, 7, 2, 3, 4], ![0, 8, 7, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨16620, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34476⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 35592⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 52332⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨24, by decide⟩],
    14134775254479536951368242425134477444645444449639487145897198339651272704⟩,
  ⟨⟨⟨![2800, 2806, 2818, 4512, 5064], 5⟩, [⟨![562, 562, 562, 900, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![564, 564, 564, 900, 1008], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0054 w150MassD5Chunk0054_checked ⟨25, by decide⟩],
    14134775254479536951368242425134477444645444449639487164325928014851342336⟩,
  ⟨⟨⟨![5304, 6090, 6678, 9960, 11568], 11⟩, [⟨![456, 615, 615, 900, 1014], 1⟩, ⟨![456, 564, 564, 900, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![456, 609, 609, 912, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 6, 5], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 9, 3, 4, 5], ![0, 9, 3, 6, 5], ![0, 9, 10, 4, 5], ![0, 9, 8, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 14388⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨19560, 0⟩⟩, [0, 1, 2, 5, 6], [3, 4, 8]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨15, 0⟩, ⟨49, 0⟩, ⟨15, 0⟩], ⟨68364, 0⟩⟩, [0, 1, 2], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 15300⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨0, 9216⟩⟩, [3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 152⟩], ⟨0, 164232⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩], ⟨68364, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨9216, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2, 2], [3, 1, 1, 2, 2, 2, 2], [1, 1, 2, 2, 2, 2], [4, 5, 5, 5, 5], [5, 5, 5, 5], [6, 7, 1], [7, 1], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨8, by decide⟩],
    14134775254479536951368242425134390332362118979026909761647173028779393024⟩,
  ⟨⟨⟨![4016, 4208, 4592, 7248, 8736], 8⟩, [⟨![528, 528, 528, 900, 1116], 1⟩, ⟨![524, 524, 524, 912, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 2, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 3444⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 15300⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 15300⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨12, by decide⟩],
    14134775254479536951368242425134390332362119612852209894190603452331065344⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0078_fast : w150D5Packet0078.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0078_checked : w150D5Packet0078.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0078_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0078_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0078) 96745881600000000 2423996928 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0079 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4428, 4752, 5328, 8136, 9756], 9⟩, [⟨![456, 564, 564, 900, 1116], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 2, 6], ![0, 7, 1, 3, 4], ![0, 7, 1, 5, 3], ![0, 7, 8, 1, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 35388⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨10044, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 35388⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨20088, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨18, by decide⟩],
    14134775254479536951368242425134390332362118979026909780075902703979462656⟩,
  ⟨⟨⟨![3984, 4176, 5088, 7248, 8304], 8⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 6], ![0, 1, 2, 5, 3], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨15300, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩], ⟨21792, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 20472⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0055 w150MassD5Chunk0055_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨2, by decide⟩],
    14134775254479536951368242425134390332362108837822107640665181775707766784⟩,
  ⟨⟨⟨![4974, 5328, 6222, 9036, 10440], 10⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 2, 5, 6], ![0, 7, 8, 2, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 3, 5], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18060, 0⟩⟩, [0, 4], [1, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨23232, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 28188⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 38532⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 49392⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 33360⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 1, 2, 3, 3, 3], [1, 2, 3, 3, 3], [2, 3, 3, 3], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨9, by decide⟩],
    14134775254479536951368242425134390332362108837822107935811961055153750016⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0079_fast : w150D5Packet0079.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0079_checked : w150D5Packet0079.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0079_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0079_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0079) 96745881600000000 901891584 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0080 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4536, 4560, 5538, 8124, 9642], 9⟩, [⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 6], ![0, 1, 2, 3, 6], ![0, 7, 1, 5, 6], ![0, 7, 2, 5, 6], ![0, 7, 2, 3, 6], ![0, 7, 8, 2, 3]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨0, 15⟩], ⟨0, 48480⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 31⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 63780⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨31, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩], ⟨48480, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 1⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 36828⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 1⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 52128⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 52128⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 0, 1, 2, 2, 2], [3, 1, 2, 2, 2], [1, 2, 2, 2], [4, 4, 4], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨16, by decide⟩],
    14134775254479536951368242425134390332362108837822107954240690730353819648⟩,
  ⟨⟨⟨![2772, 2814, 2826, 4512, 5076], 5⟩, [⟨![546, 570, 570, 900, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨17, by decide⟩],
    14134775254479536951368242425134390332359512689392840521997695806989139968⟩,
  ⟨⟨⟨![3346, 3364, 3376, 5412, 6102], 6⟩, [⟨![562, 562, 562, 900, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨19, by decide⟩],
    14134775254479536951368242425134390332359512689392840540426425482189209600⟩,
  ⟨⟨⟨![4336, 4630, 5218, 8136, 10080], 9⟩, [⟨![528, 528, 528, 900, 1116], 1⟩, ⟨![524, 524, 524, 912, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![524, 524, 524, 900, 1128], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 2, 5]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 42228⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 42228⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨8976, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 15300⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨25, by decide⟩],
    14134775254479536951368242425134346776219153732728886581664391433696575488⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0080_fast : w150D5Packet0080.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0080_checked : w150D5Packet0080.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0080_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0080_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0080) 96745881600000000 149133312 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0081 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4304, 4604, 5204, 8172, 10116], 9⟩, [⟨![456, 456, 648, 912, 1128], 1⟩, ⟨![524, 524, 524, 912, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![524, 524, 524, 900, 1128], 1⟩, ⟨![456, 552, 552, 912, 1128], 1⟩, ⟨![520, 520, 520, 912, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 1, 2, 5], ![0, 7, 1, 6, 5], ![0, 7, 8, 1, 6]], [
      ⟨⟨![⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 40656⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 40656⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [1, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨0, by decide⟩],
    14134775254479536951368242425134346776219153752535927210230475832065785856⟩,
  ⟨⟨⟨![3672, 4086, 4866, 7224, 8952], 8⟩, [⟨![456, 564, 564, 900, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 4, 7], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 10044⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨6840, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨35388, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨4, by decide⟩],
    14134775254479536951368242425134346776219153098903586467549690685344972800⟩,
  ⟨⟨⟨![2298, 2310, 3288, 4512, 5592], 5⟩, [⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨5, by decide⟩],
    14134775254479536951368242425134346776219142957698784641714478711719329792⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0081_fast : w150D5Packet0081.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0081_checked : w150D5Packet0081.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0081_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0081_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0081) 96745881600000000 154690560 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0082 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5688, 6012, 6660, 10872, 13968], 12⟩, [⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 456, 588, 900, 1200], 1⟩, ⟨![456, 522, 522, 900, 1200], 1⟩, ⟨![500, 500, 500, 900, 1200], 1⟩, ⟨![496, 496, 496, 912, 1200], 1⟩, ⟨![456, 516, 516, 912, 1200], 1⟩, ⟨![456, 456, 576, 912, 1200], 1⟩, ⟨![456, 456, 648, 912, 1128], 1⟩, ⟨![456, 552, 552, 912, 1128], 1⟩, ⟨![520, 520, 520, 912, 1128], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![524, 524, 524, 900, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 5, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨10, 0⟩], ⟨7632, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨10, 0⟩], ⟨7632, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨7872, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨23, 0⟩, ⟨11, 0⟩, ⟨17, 0⟩], ⟨40800, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨11, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨16464, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 15504⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨16464, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨17, 0⟩], ⟨40800, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 15504⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨17, by decide⟩],
    14134775254479536951368242425134324998147670812474265554255600198900252672⟩,
  ⟨⟨⟨![3732, 3858, 4110, 7248, 9852], 8⟩, [⟨![456, 456, 456, 900, 1332], 1⟩, ⟨![456, 456, 456, 912, 1320], 1⟩, ⟨![456, 456, 576, 912, 1200], 1⟩, ⟨![456, 516, 516, 912, 1200], 1⟩, ⟨![496, 496, 496, 912, 1200], 1⟩, ⟨![456, 456, 588, 900, 1200], 1⟩, ⟨![456, 522, 522, 900, 1200], 1⟩, ⟨![500, 500, 500, 900, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 10⟩], ⟨0, 7632⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩], ⟨0, 7632⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩], ⟨0, 7632⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨21, by decide⟩],
    14134775254479536951368242425134314109111929342443434726268162382317486080⟩,
  ⟨⟨⟨![3127, 3229, 3348, 5897, 5999], 6⟩, [⟨![524, 524, 524, 1014, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩, ⟨![524, 524, 592, 980, 980], 1⟩, ⟨![558, 558, 558, 963, 963], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨1, by decide⟩],
    14134775254479536951368236579127928121036378558359449781518796890340065280⟩,
  ⟨⟨⟨![2552, 2654, 2875, 4883, 5036], 5⟩, [⟨![507, 507, 609, 963, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩, ⟨![524, 524, 592, 980, 980], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨2, by decide⟩],
    14134775254479536951368236579127928121036378558359525339382518406616973312⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0082_fast : w150D5Packet0082.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0082_checked : w150D5Packet0082.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0082_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0082_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0082) 96745881600000000 2141207136 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0083 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2450, 2552, 2977, 4985, 5036], 5⟩, [⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩, ⟨![507, 507, 609, 963, 1014], 1⟩, ⟨![524, 524, 592, 980, 980], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨3, by decide⟩],
    14134775254479536951368236579127928121036378558359506449916604520222162944⟩,
  ⟨⟨⟨![2552, 2858, 2926, 4781, 4883], 5⟩, [⟨![558, 558, 558, 963, 963], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![524, 524, 592, 980, 980], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨4, by decide⟩],
    14134775254479536951368236579127928121036377924534149667404096141988462592⟩,
  ⟨⟨⟨![2957, 3365, 3637, 5693, 5948], 6⟩, [⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![524, 524, 592, 980, 980], 1⟩, ⟨![507, 507, 609, 963, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨6, by decide⟩],
    14134775254479536951368236579127928121036377924534225225267817658265370624⟩,
  ⟨⟨⟨![2855, 3263, 3739, 5795, 5948], 6⟩, [⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![524, 524, 592, 980, 980], 1⟩, ⟨![507, 507, 609, 963, 1014], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨8, by decide⟩],
    14134775254479536951368236579127928121036377924534206335801903771870560256⟩,
  ⟨⟨⟨![2382, 2943, 3045, 4662, 4968], 5⟩, [⟨![456, 609, 609, 912, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨9, by decide⟩],
    14134775254479536951368236579127928121036377924534225520414596937711353856⟩,
  ⟨⟨⟨![2654, 2858, 3028, 4679, 4781], 5⟩, [⟨![558, 558, 558, 963, 963], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![524, 524, 592, 980, 980], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨10, by decide⟩],
    14134775254479536951368236579127928121036367783329347841568884168362819584⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0083_fast : w150D5Packet0083.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0083_checked : w150D5Packet0083.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0083_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0083_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0083) 96745881600000000 7577025120 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0084 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3566, 3872, 4399, 6503, 6860], 7⟩, [⟨![507, 507, 660, 912, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![524, 524, 592, 980, 980], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![507, 507, 609, 963, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4260⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4260⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨13, by decide⟩],
    14134775254479536951368236579127928121036367783329423399432605684639727616⟩,
  ⟨⟨⟨![3464, 3770, 4501, 6605, 6860], 7⟩, [⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![507, 507, 609, 963, 1014], 1⟩, ⟨![524, 524, 592, 980, 980], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5832, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5832, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨16, by decide⟩],
    14134775254479536951368236579127928121036367783329404509966691798244917248⟩,
  ⟨⟨⟨![2722, 2926, 3028, 4611, 4713], 5⟩, [⟨![592, 592, 592, 912, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 558, 963, 963], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨17, by decide⟩],
    14134775254479536951368236579127928121033771634900080427754618920198209536⟩,
  ⟨⟨⟨![2569, 2671, 2722, 4934, 5104], 5⟩, [⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![524, 524, 524, 1014, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩, ⟨![524, 524, 524, 980, 1048], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨18, by decide⟩],
    14134775254479536951368236579127841008750446798112803157619294357677932544⟩,
  ⟨⟨⟨![2518, 2620, 2671, 5036, 5155], 5⟩, [⟨![507, 507, 507, 1014, 1065], 1⟩, ⟨![524, 524, 524, 1014, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩, ⟨![524, 524, 524, 980, 1048], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨19, by decide⟩],
    14134775254479536951368236579127841008750446817919843786185378756047142912⟩,
  ⟨⟨⟨![3008, 3110, 3467, 5795, 6220], 6⟩, [⟨![507, 507, 609, 963, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩, ⟨![524, 524, 524, 980, 1048], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 1, 5, 2, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 456⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨0, by decide⟩],
    14134775254479536951368236579127841008750446798112878715483015873954840576⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0084_fast : w150D5Packet0084.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0084_checked : w150D5Packet0084.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0084_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0084_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0084) 96745881600000000 8226484416 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0085 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2906, 3008, 3365, 5948, 6373], 6⟩, [⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![507, 507, 507, 1014, 1065], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩, ⟨![524, 524, 524, 980, 1048], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 456⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨2, by decide⟩],
    14134775254479536951368236579127841008750446817919919344049100272324050944⟩,
  ⟨⟨⟨![2382, 2484, 3045, 4917, 5172], 5⟩, [⟨![507, 507, 609, 963, 1014], 1⟩, ⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨3, by decide⟩],
    14134775254479536951368236579127841008750446798112859826017101987560030208⟩,
  ⟨⟨⟨![2331, 2433, 2994, 4968, 5274], 5⟩, [⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨4, by decide⟩],
    14134775254479536951368236579127841008750446817919900454583186385929240576⟩,
  ⟨⟨⟨![2450, 2654, 2858, 4730, 5308], 5⟩, [⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![524, 524, 524, 980, 1048], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨5, by decide⟩],
    14134775254479536951368236579127841008750446798112879010629795153400823808⟩,
  ⟨⟨⟨![3311, 3566, 3872, 6860, 7591], 7⟩, [⟨![456, 507, 507, 1014, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![524, 524, 524, 980, 1048], 1⟩, ⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![507, 507, 507, 1014, 1065], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨8, by decide⟩],
    14134775254479536951368236579127841008750446817919919639195879551770034176⟩,
  ⟨⟨⟨![2433, 2637, 3045, 4713, 5172], 5⟩, [⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![507, 507, 609, 963, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨9, by decide⟩],
    14134775254479536951368236579127841008750446164287578601368315125603237888⟩,
  ⟨⟨⟨![2331, 2535, 3147, 4815, 5172], 5⟩, [⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![507, 507, 609, 963, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨10, by decide⟩],
    14134775254479536951368236579127841008750446164287559711902401239208427520⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0085_fast : w150D5Packet0085.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0085_checked : w150D5Packet0085.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0085_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0085_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0085) 96745881600000000 10174862304 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0086 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2838, 3297, 3603, 5574, 6288], 6⟩, [⟨![456, 609, 609, 912, 1014], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨12, by decide⟩],
    14134775254479536951368236579127841008750446164287578896515094405049221120⟩,
  ⟨⟨⟨![2518, 2620, 2824, 4628, 5410], 5⟩, [⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![524, 524, 524, 912, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![524, 524, 524, 980, 1048], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨13, by decide⟩],
    14134775254479536951368236579127841008750446798112879029058524828600893440⟩,
  ⟨⟨⟨![3869, 4022, 4328, 7772, 8809], 8⟩, [⟨![490, 490, 490, 1014, 1116], 1⟩, ⟨![524, 524, 524, 912, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![524, 524, 524, 980, 1048], 1⟩, ⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![456, 507, 507, 1014, 1116], 1⟩, ⟨![507, 507, 507, 1014, 1065], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4512, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4512, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4512, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨17, by decide⟩],
    14134775254479536951368236579127841008750446817919919657624609226970103808⟩,
  ⟨⟨⟨![2484, 2586, 3147, 4611, 5172], 5⟩, [⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![507, 507, 609, 963, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨18, by decide⟩],
    14134775254479536951368236579127841008750436023082776775533103151977594880⟩,
  ⟨⟨⟨![2382, 2484, 3249, 4713, 5172], 5⟩, [⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![507, 507, 609, 963, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0059 w150MassD5Chunk0059_checked ⟨19, by decide⟩],
    14134775254479536951368236579127841008750436023082757886067189265582784512⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0086_fast : w150D5Packet0086.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0086_checked : w150D5Packet0086.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0086_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0086_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0086) 96745881600000000 8442970848 = true := by decide +kernel

end Goldbach.DS7.Finite

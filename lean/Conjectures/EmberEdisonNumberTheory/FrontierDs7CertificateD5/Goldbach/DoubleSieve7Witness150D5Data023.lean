import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data011

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data023 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0017 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5904, 7560, 7632, 7992, 14112], 12⟩, [⟨![456, 660, 660, 660, 1164], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![492, 624, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 10, 3, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 11, 10, 3, 4], ![0, 11, 6, 3, 4], ![0, 11, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨660, 0⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 3960⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2, 10], [3, 4, 5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 10200⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨4620, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3300⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨6240, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 4416⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 7, 8, 8, 8], [0, 8, 8, 8], [8, 8, 8], [9, 9], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨3, by decide⟩],
    14134775254479536951368417805330804706495248311387933231910393580670156800⟩,
  ⟨⟨⟨![5742, 6966, 7422, 7992, 15078], 12⟩, [⟨![456, 642, 642, 660, 1200], 1⟩, ⟨![456, 570, 570, 660, 1344], 1⟩, ⟨![456, 564, 564, 672, 1344], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![456, 636, 636, 672, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![492, 624, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 9648⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩], ⟨9864, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨1, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩], ⟨10728, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 4824⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨4, 0⟩], ⟨10512, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨216, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5256, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩], ⟨10728, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨216, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩], ⟨5040, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 1, 1, 7, 7], [1, 1, 7, 7], [6, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨15, by decide⟩],
    14134775254479536951368417805330793817462113130991171643572432985877643264⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0017_fast : w150D5Packet0017.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0017_checked : w150D5Packet0017.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0017_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0017_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0017) 96745881600000000 1866364416 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0018 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4044, 4224, 4584, 5328, 10620], 8⟩, [⟨![530, 530, 530, 660, 1350], 1⟩, ⟨![526, 526, 526, 672, 1350], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩, ⟨![558, 558, 558, 660, 1266], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![474, 558, 558, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 14⟩], ⟨0, 6060⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 10560⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 5280⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨19, by decide⟩],
    14134775254479536951368417805330793817462113764816471794571614682393608192⟩,
  ⟨⟨⟨![7734, 8448, 9564, 10656, 21198], 16⟩, [⟨![456, 567, 567, 660, 1350], 1⟩, ⟨![558, 558, 558, 660, 1266], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![474, 558, 558, 660, 1350], 1⟩, ⟨![456, 561, 561, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![456, 564, 564, 672, 1344], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![456, 570, 570, 660, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 9, 2], ![0, 7, 8, 2, 3], ![0, 7, 8, 10, 9], ![0, 7, 11, 10, 9], ![0, 12, 13, 1, 2], ![0, 12, 13, 9, 2], ![0, 12, 1, 2, 3], ![0, 12, 1, 5, 3], ![0, 12, 8, 9, 2], ![0, 12, 8, 2, 3], ![0, 12, 8, 10, 9], ![0, 12, 14, 13, 9], ![0, 12, 14, 10, 9], ![0, 15, 11, 10, 9], ![0, 15, 14, 13, 9], ![0, 15, 14, 10, 9]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 24⟩], ⟨0, 36486⟩⟩, [0, 10], [1, 2, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4248, 0⟩⟩, [0, 1, 2, 10, 11], [3, 4, 5, 6, 7, 12, 13, 14]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨31, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨41292, 0⟩⟩, [0, 1, 2], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨6516, 0⟩⟩, [0, 1, 2, 10, 11], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 31⟩, ⟨0, 37⟩, ⟨0, 48⟩], ⟨0, 72972⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨34, 0⟩], ⟨61908, 0⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1794, 0⟩⟩, [3, 5, 13], [6, 7, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 31⟩], ⟨0, 16368⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [3, 4, 5, 6, 7, 12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30954⟩⟩, [4, 12], [5, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨28248, 0⟩⟩, [4, 12], [6, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨33, 0⟩, ⟨31, 0⟩, ⟨32, 0⟩], ⟨56496, 0⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨31, 0⟩], ⟨37014, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 20646⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨31, 0⟩], ⟨16368, 0⟩⟩, [8, 9], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨31, 0⟩], ⟨53568, 0⟩⟩, [8, 9], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨31, 0⟩, ⟨29, 0⟩, ⟨31, 0⟩], ⟨53568, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨4824, 0⟩⟩, [15, 18], [16, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 9648⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [5, 5, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [9, 10, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [6, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [12, 13, 13, 14, 14, 14, 15, 15, 16, 16, 16], [13, 13, 14, 14, 14, 15, 15, 16, 16, 16], [0, 1, 1, 1, 3, 3, 16, 16, 16], [1, 1, 1, 3, 3, 16, 16, 16], [9, 10, 8, 8, 16, 16, 16], [6, 8, 8, 16, 16, 16], [8, 8, 16, 16, 16], [17, 16, 16, 16], [16, 16, 16], [18, 18], [17], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨17, by decide⟩],
    14134775254479536951368417805330793817462113130991171680456913934042005504⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0018_fast : w150D5Packet0018.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0018_checked : w150D5Packet0018.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0018_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0018_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0018) 96745881600000000 1100957184 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0019 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6234, 6654, 7584, 7992, 14736], 12⟩, [⟨![540, 540, 660, 660, 1200], 1⟩, ⟨![534, 534, 660, 672, 1200], 1⟩, ⟨![558, 558, 612, 672, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![558, 558, 624, 660, 1200], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 8⟩, ⟨0, 15⟩], ⟨0, 31380⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 900⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 6⟩], ⟨0, 5160⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨4620, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 9⟩], ⟨0, 9420⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 10980⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 4620⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 11⟩], ⟨0, 7920⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3300⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 9240⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨29, by decide⟩],
    14134775254479536951368417805330793817462102989786369227441973603499769856⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0019_fast : w150D5Packet0019.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0019_checked : w150D5Packet0019.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0019_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0019_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0019) 96745881600000000 984130560 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0020 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7962, 9018, 10038, 10656, 19926], 16⟩, [⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![492, 624, 624, 660, 1200], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 11, 3], ![0, 9, 12, 2, 3], ![0, 9, 12, 11, 3], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 13, 10, 11, 3], ![0, 13, 14, 6, 3], ![0, 13, 14, 11, 3], ![0, 15, 1, 2, 3], ![0, 15, 1, 6, 3], ![0, 15, 12, 2, 3], ![0, 15, 12, 11, 3], ![0, 15, 14, 6, 3], ![0, 15, 14, 11, 3]], [
      ⟨⟨![⟨24, 0⟩, ⟨4, 0⟩, ⟨35, 0⟩, ⟨28, 0⟩], ⟨55020, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 8⟩], ⟨1380, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩, ⟨0, 4⟩], ⟨4680, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 16, 18, 19, 22], [6, 7, 8, 9, 10, 11, 14, 15, 17, 20, 21, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3168⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 12600⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨7980, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨3, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨47040, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3300⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨4, 0⟩, ⟨59, 0⟩, ⟨4, 0⟩], ⟨65964, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩], ⟨0, 2724⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 1⟩], ⟨0, 15336⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 900⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9864⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 2⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 12612⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 7164⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [10, 20], [11, 21]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨4, 0⟩, ⟨11, 0⟩, ⟨0, 3⟩], ⟨12792, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 4⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 22032⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 6264⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 10⟩], ⟨0, 8964⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 10764⟩⟩, [20, 21], [22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 15, 15, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [15, 15, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [16, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [17, 3, 3, 18, 18, 19, 19, 19, 19, 19, 19], [3, 3, 18, 18, 19, 19, 19, 19, 19, 19], [14, 20, 20, 19, 19, 19, 19, 19, 19], [20, 20, 19, 19, 19, 19, 19, 19], [3, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19], [21, 3, 3, 22, 22], [3, 3, 22, 22], [16, 23, 23], [23, 23], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0012 w150MassD5Chunk0012_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨2, by decide⟩],
    14134775254479536951368417805330793817462102989786369817737221012252000256⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0020_fast : w150D5Packet0020.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0020_checked : w150D5Packet0020.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0020_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0020_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0020) 96745881600000000 858221568 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0021 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7962, 8058, 9978, 10656, 20946], 16⟩, [⟨![465, 465, 660, 660, 1350], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![459, 459, 660, 672, 1350], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![558, 558, 558, 660, 1266], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 11, 5, 4], ![0, 9, 11, 10, 4], ![0, 9, 11, 10, 12], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 14, 8, 5, 4], ![0, 14, 8, 7, 4], ![0, 14, 13, 10, 12], ![0, 14, 13, 15, 12], ![0, 14, 13, 7, 4], ![0, 14, 13, 10, 4], ![0, 14, 11, 5, 4], ![0, 14, 11, 10, 4], ![0, 14, 11, 10, 12]], [
      ⟨⟨![⟨0, 8⟩, ⟨8, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨660, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2, 12], [3, 4, 5, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨1, 0⟩], ⟨0, 3840⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 57⟩, ⟨0, 62⟩, ⟨0, 62⟩], ⟨0, 106020⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 8⟩, ⟨0, 3⟩], ⟨0, 10980⟩⟩, [0, 1, 2, 3, 4, 5], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨13860, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩], ⟨0, 5940⟩⟩, [4, 15], [5, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 21⟩, ⟨0, 22⟩, ⟨0, 10⟩], ⟨0, 30420⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 2⟩], ⟨0, 5820⟩⟩, [6, 7], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 31⟩], ⟨0, 18600⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 6480⟩⟩, [6, 7, 8, 9, 10, 11], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 67⟩, ⟨0, 1⟩, ⟨0, 66⟩, ⟨0, 34⟩], ⟨0, 97620⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 33⟩, ⟨0, 16⟩], ⟨0, 47220⟩⟩, [9, 21], [10, 22]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2910⟩⟩, [9, 21], [11, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 33⟩, ⟨0, 17⟩], ⟨0, 48810⟩⟩, [10, 22], [11, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 65⟩, ⟨0, 62⟩, ⟨62, 0⟩], ⟨0, 31620⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 3⟩, ⟨0, 62⟩, ⟨0, 0⟩], ⟨0, 72540⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 8⟩, ⟨0, 3⟩], ⟨0, 10980⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 62⟩, ⟨0, 31⟩], ⟨0, 89280⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5160⟩⟩, [15, 16], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 31⟩, ⟨0, 24⟩], ⟨0, 52110⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨31, 0⟩, ⟨0, 0⟩], ⟨36270, 0⟩⟩, [17, 18], [19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨6480, 0⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 62⟩, ⟨31, 0⟩], ⟨0, 52080⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨31, 0⟩], ⟨18600, 0⟩⟩, [19, 20], [21, 22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 6, 6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 12, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 14, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [15, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [2, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17, 17, 17, 17], [7, 18, 18, 19, 19, 20, 20, 20], [18, 18, 19, 19, 20, 20, 20], [21, 22, 22, 23, 23, 23], [22, 22, 23, 23, 23], [24, 25, 25, 25], [25, 25, 25], [13, 14], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0013 w150MassD5Chunk0013_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨1, by decide⟩],
    14134775254479536951368417805330793817462102989786369854621701960416362496⟩,
  ⟨⟨⟨![4492, 4624, 4690, 5328, 9666], 8⟩, [⟨![580, 580, 580, 660, 1200], 1⟩, ⟨![576, 576, 576, 672, 1200], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩, ⟨![570, 570, 570, 660, 1230], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![570, 570, 600, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 8760⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 6⟩], ⟨0, 3960⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨0, 1980⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨5, by decide⟩],
    14134775254479536951368417805330793817459506841356950697900258725711577088⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0021_fast : w150D5Packet0021.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0021_checked : w150D5Packet0021.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0021_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0021_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0021) 96745881600000000 133830144 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0022 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6600, 6900, 7158, 7992, 14550], 12⟩, [⟨![558, 558, 624, 660, 1200], 1⟩, ⟨![570, 570, 570, 660, 1230], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![570, 570, 600, 660, 1200], 1⟩, ⟨![558, 558, 612, 672, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 3], ![0, 7, 8, 9, 3], ![0, 10, 1, 2, 3], ![0, 10, 1, 5, 3], ![0, 10, 11, 5, 3], ![0, 10, 11, 9, 3], ![0, 10, 8, 2, 3], ![0, 10, 8, 9, 3]], [
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩], ⟨11880, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 6, 7, 8], [3, 4, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 7⟩, ⟨0, 4⟩, ⟨0, 11⟩], ⟨0, 19800⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨7, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩], ⟨11880, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 7⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 11496⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 9⟩], ⟨0, 8304⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6696⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 3960⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 10200⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨7, 0⟩], ⟨3504, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 1, 1], [8, 8, 1, 1], [1, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨17, by decide⟩],
    14134775254479536951368417805330793817459506841357101813627708355335159808⟩,
  ⟨⟨⟨![6444, 7020, 7092, 7992, 14652], 12⟩, [⟨![492, 624, 624, 660, 1200], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![570, 570, 570, 660, 1230], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 11, 6, 2, 5], ![0, 11, 7, 2, 5], ![0, 11, 7, 10, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5748⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 1⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 11496⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 10⟩], ⟨0, 7848⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [3, 10], [4, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 15180⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨1, 0⟩], ⟨0, 11880⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 2⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 19800⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 2⟩, ⟨0, 11⟩, ⟨3, 0⟩], ⟨0, 10560⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 16⟩, ⟨3, 0⟩, ⟨0, 11⟩], ⟨0, 19800⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [2, 2], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨29, by decide⟩],
    14134775254479536951368417805330793817459506841357102403922955764087390208⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0022_fast : w150D5Packet0022.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0022_checked : w150D5Packet0022.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0022_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0022_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0022) 96745881600000000 135986688 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0023 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4464, 4500, 4536, 5328, 9972], 8⟩, [⟨![558, 558, 558, 660, 1266], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![570, 570, 570, 660, 1230], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨33, by decide⟩],
    14134775254479536951368417805330793817459506841357102440807436712251752448⟩,
  ⟨⟨⟨![5800, 6184, 6952, 7992, 16272], 12⟩, [⟨![530, 530, 530, 660, 1350], 1⟩, ⟨![524, 524, 524, 660, 1368], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 558, 558, 672, 1356], 1⟩, ⟨![524, 524, 524, 672, 1356], 1⟩, ⟨![526, 526, 526, 672, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![474, 558, 558, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 3, 5, 6], ![0, 7, 3, 5, 6], ![0, 7, 8, 3, 5], ![0, 7, 8, 9, 5], ![0, 10, 2, 3, 4], ![0, 10, 2, 3, 5], ![0, 10, 8, 3, 5], ![0, 10, 8, 9, 5], ![0, 10, 11, 2, 5], ![0, 10, 11, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨54060, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩, ⟨34, 0⟩], ⟨76500, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 14⟩], ⟨0, 6060⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨38250, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨40, 0⟩, ⟨34, 0⟩, ⟨51, 0⟩], ⟨87720, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨20, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨27030, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 7⟩], ⟨0, 3030⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 2, 2, 8, 8], [2, 2, 8, 8], [6, 9, 9], [9, 9], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨45, by decide⟩],
    14134775254479536951368417805330788372944243029801056380577895774102224896⟩,
  ⟨⟨⟨![4304, 4604, 5204, 6012, 12276], 9⟩, [⟨![456, 456, 648, 672, 1368], 1⟩, ⟨![524, 524, 524, 660, 1368], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 558, 558, 672, 1356], 1⟩, ⟨![524, 524, 524, 672, 1356], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 552, 552, 672, 1368], 1⟩, ⟨![520, 520, 520, 672, 1368], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 6], ![0, 1, 5, 2, 3], ![0, 7, 1, 3, 4], ![0, 7, 1, 5, 3], ![0, 7, 8, 1, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 12792⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨12792, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨3, by decide⟩],
    14134775254479536951368417805330788372944243049608097009143980172471435264⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0023_fast : w150D5Packet0023.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0023_checked : w150D5Packet0023.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0023_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0023_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0023) 96745881600000000 394647552 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0024 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5520, 6144, 7296, 7992, 16248], 12⟩, [⟨![456, 567, 567, 660, 1350], 1⟩, ⟨![456, 561, 561, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩, ⟨![456, 558, 558, 672, 1356], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![474, 558, 558, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 7, 3, 8, 4], ![0, 7, 3, 9, 8], ![0, 7, 2, 3, 4], ![0, 10, 3, 8, 4], ![0, 10, 3, 9, 8], ![0, 10, 3, 4, 5], ![0, 10, 3, 5, 6], ![0, 10, 8, 4, 5], ![0, 10, 8, 11, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 34⟩], ⟨0, 61908⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 31⟩], ⟨0, 16368⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 4248⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 34⟩], ⟨0, 76500⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5160⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4248, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 31⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 41292⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 51⟩], ⟨0, 46428⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨10308, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨34, 0⟩], ⟨35208, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨0, 4284⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨252, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 14⟩], ⟨3528, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [7, 8, 8, 9, 9], [8, 8, 9, 9], [10, 11, 11], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨15, by decide⟩],
    14134775254479536951368417805330788372944242395975756266463195025750622208⟩,
  ⟨⟨⟨![3684, 3708, 5256, 5328, 10824], 8⟩, [⟨![465, 465, 660, 660, 1350], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![459, 459, 660, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 2, 6, 5], ![0, 7, 1, 6, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5160, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨6480, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨6480, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨19, by decide⟩],
    14134775254479536951368417805330788372944232254770954440627983052124979200⟩,
  ⟨⟨⟨![3780, 3978, 4374, 5328, 11340], 8⟩, [⟨![456, 456, 456, 660, 1572], 1⟩, ⟨![456, 456, 456, 672, 1560], 1⟩, ⟨![456, 456, 648, 672, 1368], 1⟩, ⟨![456, 552, 552, 672, 1368], 1⟩, ⟨![520, 520, 520, 672, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![524, 524, 524, 660, 1368], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 9192⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 16⟩], ⟨0, 9192⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 16⟩], ⟨0, 9192⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨23, by decide⟩],
    14134775254479536951368417805330785650685307682100389302147120718325743616⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0024_fast : w150D5Packet0024.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0024_checked : w150D5Packet0024.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0024_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0024_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0024) 96745881600000000 1544251392 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0025 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6304, 6440, 6508, 6744, 10004], 10⟩, [⟨![660, 660, 660, 672, 948], 1⟩, ⟨![660, 660, 660, 676, 944], 1⟩, ⟨![1910, 1910, 1910, 2028, 3042], 3⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩, ⟨![638, 638, 638, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 35⟩], ⟨0, 27480⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 35⟩], ⟨0, 23520⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 35⟩], ⟨0, 23520⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨27, by decide⟩],
    14134775254479536951368324269226167975208863846086598961891986547914309632⟩,
  ⟨⟨⟨![9526, 10002, 10240, 10792, 17040], 16⟩, [⟨![638, 638, 638, 672, 1014], 1⟩, ⟨![604, 604, 604, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![1808, 1808, 1808, 2028, 3348], 3⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩, ⟨![1910, 1910, 1910, 2028, 3042], 3⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 3, 4], ![0, 7, 10, 9, 4], ![0, 11, 6, 5, 4], ![0, 11, 8, 5, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨43, 0⟩], ⟨28896, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨43, 0⟩], ⟨28896, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨62, 0⟩, ⟨11, 0⟩], ⟨60984, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39444, 0⟩⟩, [0, 1, 2, 3, 4, 7], [5, 6, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 6⟩, ⟨62, 0⟩, ⟨11, 0⟩], ⟨60984, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨11, 0⟩], ⟨6116, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 8⟩, ⟨94, 0⟩, ⟨43, 0⟩], ⟨111198, 0⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨0, 33⟩], ⟨0, 18348⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨35, 0⟩, ⟨188, 0⟩, ⟨86, 0⟩], ⟨222396, 0⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [0, 3, 3, 4, 4, 5, 5, 5], [3, 3, 4, 4, 5, 5, 5], [6, 7, 7, 5, 5, 5], [7, 7, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [8, 8], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨9, by decide⟩],
    14134775254479536951368324269226080862922932085839952337992484015252176896⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0025_fast : w150D5Packet0025.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0025_checked : w150D5Packet0025.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0025_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0025_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0025) 96745881600000000 314475520 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0026 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7842, 8542, 8892, 9440, 15684], 14⟩, [⟨![604, 604, 604, 672, 1116], 1⟩, ⟨![600, 600, 600, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![600, 600, 600, 676, 1124], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩, ⟨![1808, 1808, 1808, 2028, 3348], 3⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 3, 4], ![0, 7, 10, 9, 4], ![0, 11, 6, 5, 4], ![0, 11, 8, 5, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨30240, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨30240, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨27180, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 3, 4, 7], [5, 6, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨27180, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨14, 0⟩], ⟨8804, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨41, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩], ⟨111780, 0⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 42⟩], ⟨0, 26412⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩], ⟨111780, 0⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [0, 3, 3, 4, 4, 5, 5, 5], [3, 3, 4, 4, 5, 5, 5], [6, 7, 7, 5, 5, 5], [7, 7, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [8, 8], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨21, by decide⟩],
    14134775254479536951368324269226037306779966205716629025466271996617687040⟩,
  ⟨⟨⟨![6140, 6684, 6956, 7424, 12396], 11⟩, [⟨![1796, 1796, 1796, 2028, 3384], 3⟩, ⟨![600, 600, 600, 672, 1128], 1⟩, ⟨![600, 600, 600, 676, 1124], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 43⟩, ⟨0, 45⟩], ⟨0, 111240⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 80820⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 45⟩], ⟨0, 111240⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 80820⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨27, by decide⟩],
    14134775254479536951368324269226037306779966215620149339749314195777126400⟩,
  ⟨⟨⟨![3748, 5030, 5130, 5392, 9500], 8⟩, [⟨![456, 636, 636, 672, 1200], 1⟩, ⟨![456, 634, 634, 676, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 2940⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 12⟩], ⟨0, 5880⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 8280⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨31, by decide⟩],
    14134775254479536951368324269226015528711089565192708629446612822777659392⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0026_fast : w150D5Packet0026.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0026_checked : w150D5Packet0026.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0026_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0026_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0026) 96745881600000000 95437824 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0027 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6194, 6998, 7720, 8088, 14200], 12⟩, [⟨![534, 534, 660, 672, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![558, 558, 612, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 6996⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨35, 0⟩], ⟨25908, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨11, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩], ⟨26676, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9396⟩⟩, [1, 6, 8, 9], [2, 7, 10, 11]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨34, 0⟩, ⟨26, 0⟩, ⟨47, 0⟩], ⟨98940, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 13860⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨32904, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 9324⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨14112, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3, 6, 6, 7, 7], [6, 6, 7, 7], [5, 3, 3], [3, 3], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨10, by decide⟩],
    14134775254479536951368324269226015528711079423987906213316153440399785984⟩,
  ⟨⟨⟨![5732, 7460, 7720, 8088, 14200], 12⟩, [⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 5, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9396⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨12, 0⟩], ⟨6996, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 6084⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩], ⟨0, 11028⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 6996⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 15828⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 8484⟩⟩, [6, 7], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 0, 0], [0, 0], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨22, by decide⟩],
    14134775254479536951368324269226015528711079423987906803611400849152016384⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0027_fast : w150D5Packet0027.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0027_checked : w150D5Packet0027.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0027_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0027_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0027) 96745881600000000 221801472 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0028 : List (ChamberPacket 4) := [
  ⟨⟨⟨![11026, 11926, 12376, 13488, 23184], 20⟩, [⟨![600, 600, 600, 672, 1128], 1⟩, ⟨![576, 576, 576, 672, 1200], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![1724, 1724, 1724, 2028, 3600], 3⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![1796, 1796, 1796, 2028, 3384], 3⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 5, 4], ![0, 7, 10, 9, 4], ![0, 11, 7, 8, 9], ![0, 11, 7, 10, 9], ![0, 11, 12, 10, 9], ![0, 11, 12, 13, 9], ![0, 11, 14, 8, 9], ![0, 11, 14, 13, 9], ![0, 15, 6, 5, 4], ![0, 15, 10, 5, 4], ![0, 15, 10, 9, 4], ![0, 15, 12, 10, 9], ![0, 15, 12, 13, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨19, 0⟩], ⟨12768, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨19, 0⟩], ⟨12768, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨600, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨11, 0⟩, ⟨5, 0⟩], ⟨15960, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩], ⟨14568, 0⟩⟩, [0, 1, 2], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨9600, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨95, 0⟩], ⟨73440, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩], ⟨12960, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩], ⟨13968, 0⟩⟩, [3, 4, 5, 6, 7, 8], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨152, 0⟩], ⟨111744, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨95, 0⟩, ⟨0, 85⟩, ⟨294, 0⟩, ⟨95, 0⟩], ⟨246240, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨49, 0⟩], ⟨32928, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨4488, 0⟩⟩, [9, 10, 13], [11, 12, 14]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨14, 0⟩, ⟨18, 0⟩, ⟨15, 0⟩], ⟨38880, 0⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩], ⟨9480, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨43, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩], ⟨121128, 0⟩⟩, [11, 18], [12, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 45⟩], ⟨0, 28440⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨55, 0⟩, ⟨19, 0⟩], ⟨46968, 0⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨50, 0⟩, ⟨32, 0⟩], ⟨79104, 0⟩⟩, [15], [18, 19]⟩,
      ⟨⟨![⟨874, 0⟩, ⟨0, 776⟩, ⟨2695, 0⟩, ⟨931, 0⟩], ⟨2301432, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩], ⟨121128, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [0, 5, 5, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [5, 5, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [6, 9, 9, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [9, 9, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [10, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [11, 12, 12, 13, 13, 14, 14, 14, 14, 14], [12, 12, 13, 13, 14, 14, 14, 14, 14], [15, 16, 16, 14, 14, 14, 14, 14], [16, 16, 14, 14, 14, 14, 14], [12, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14], [17, 17, 18, 18], [19, 20, 20], [20, 20], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨3, by decide⟩],
    14134775254479536951368324269226015528708483275558487683774438562611593216⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0028_fast : w150D5Packet0028.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0028_checked : w150D5Packet0028.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0028_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0028_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0028) 96745881600000000 302155776 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0029 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8432, 9504, 10120, 10784, 18760], 16⟩, [⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![558, 558, 612, 672, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 11, 3], ![0, 9, 12, 2, 3], ![0, 9, 12, 11, 3], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 13, 10, 11, 3], ![0, 13, 14, 6, 3], ![0, 13, 14, 11, 3], ![0, 15, 1, 2, 3], ![0, 15, 1, 6, 3], ![0, 15, 12, 2, 3], ![0, 15, 12, 11, 3], ![0, 15, 14, 6, 3], ![0, 15, 14, 11, 3]], [
      ⟨⟨![⟨255, 0⟩, ⟨225, 0⟩, ⟨49, 0⟩, ⟨255, 0⟩], ⟨471540, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩], ⟨0, 10740⟩⟩, [0, 1, 4, 18], [2, 3, 5, 19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 32⟩], ⟨0, 3648⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 16, 18, 19, 22], [6, 7, 8, 9, 10, 11, 14, 15, 17, 20, 21, 23]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩], ⟨0, 9600⟩⟩, [0, 1, 2, 3, 4, 5, 18, 19], [12, 13, 14, 15, 16, 17, 22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨17832, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨75, 0⟩, ⟨16, 0⟩, ⟨80, 0⟩], ⟨153600, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨765, 0⟩, ⟨705, 0⟩, ⟨98, 0⟩, ⟨0, 0⟩], ⟨884940, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [6, 7, 10, 20], [8, 9, 11, 21]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 10512⟩⟩, [6, 7, 8, 9, 10, 11, 20, 21], [12, 13, 14, 15, 16, 17, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 34020⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩], ⟨51804, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 1368⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 11400⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨15, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩], ⟨21600, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩], ⟨0, 12996⟩⟩, [14, 15], [16, 17]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [13, 14, 14, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [14, 14, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [9, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [15, 3, 3, 16, 16, 17, 17, 17, 17, 17, 17], [3, 3, 16, 16, 17, 17, 17, 17, 17, 17], [13, 18, 18, 17, 17, 17, 17, 17, 17], [18, 18, 17, 17, 17, 17, 17, 17], [3, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17], [1, 3, 3, 4, 4], [3, 3, 4, 4], [9, 11, 11], [11, 11], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨27, by decide⟩],
    14134775254479536951368324269226015528708483275558638799501888192235175936⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0029_fast : w150D5Packet0029.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0029_checked : w150D5Packet0029.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0029_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0029_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0029) 96745881600000000 84722688 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0030 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5872, 7560, 7600, 8088, 14080], 12⟩, [⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 10, 3, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 11, 10, 3, 4], ![0, 11, 6, 3, 4], ![0, 11, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 10740⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [0, 1, 2, 10], [3, 4, 5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 9600⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨4020, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9396⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨18060, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 10512⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 7, 8, 8, 8], [0, 8, 8, 8], [8, 8, 8], [9, 9], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨39, by decide⟩],
    14134775254479536951368324269226015528708483275558639389797135600987406336⟩,
  ⟨⟨⟨![5766, 6894, 7382, 8088, 15070], 12⟩, [⟨![456, 636, 636, 672, 1200], 1⟩, ⟨![456, 564, 564, 672, 1344], 1⟩, ⟨![456, 562, 562, 676, 1344], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 634, 634, 676, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨37, 0⟩], ⟨26136, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩], ⟨8496, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨13, 0⟩, ⟨85, 0⟩, ⟨49, 0⟩], ⟨128088, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 2940⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨128088, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨8496, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 12⟩], ⟨0, 5880⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨25, 0⟩], ⟨20256, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 1, 1, 7, 7], [1, 1, 7, 7], [6, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨11, by decide⟩],
    14134775254479536951368324269226004639675348095161877801459175006194892800⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0030_fast : w150D5Packet0030.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0030_checked : w150D5Packet0030.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0030_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0030_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0030) 96745881600000000 683174400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0031 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5056, 5252, 5644, 6744, 13304], 10⟩, [⟨![526, 526, 526, 672, 1350], 1⟩, ⟨![1574, 1574, 1574, 2028, 4050], 3⟩, ⟨![558, 558, 558, 676, 1250], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![458, 558, 558, 676, 1350], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 9700⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 50⟩], ⟨0, 33600⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 25⟩], ⟨0, 16800⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨15, by decide⟩],
    14134775254479536951368324269226004639675348728987177952458356702710857728⟩,
  ⟨⟨⟨![7710, 8376, 9556, 10784, 21174], 16⟩, [⟨![456, 561, 561, 672, 1350], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![558, 558, 558, 676, 1250], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![458, 558, 558, 676, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩, ⟨![456, 559, 559, 676, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![456, 562, 562, 676, 1344], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![456, 564, 564, 672, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 9, 2], ![0, 7, 8, 2, 3], ![0, 7, 8, 10, 9], ![0, 7, 11, 10, 9], ![0, 12, 13, 1, 2], ![0, 12, 13, 9, 2], ![0, 12, 1, 2, 3], ![0, 12, 1, 5, 3], ![0, 12, 8, 9, 2], ![0, 12, 8, 2, 3], ![0, 12, 8, 10, 9], ![0, 12, 14, 13, 9], ![0, 12, 14, 10, 9], ![0, 15, 11, 10, 9], ![0, 15, 14, 13, 9], ![0, 15, 14, 10, 9]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 25⟩], ⟨0, 36330⟩⟩, [0, 10], [1, 2, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4260, 0⟩⟩, [0, 1, 2, 10, 11], [3, 4, 5, 6, 7, 12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨39060, 0⟩⟩, [0, 1, 2], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2916, 0⟩⟩, [0, 1, 2, 10, 11], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 50⟩], ⟨0, 72660⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨101, 0⟩, ⟨103, 0⟩, ⟨102, 0⟩], ⟨183900, 0⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1794, 0⟩⟩, [3, 5, 13], [6, 7, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 99⟩], ⟨0, 62460⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [3, 4, 5, 6, 7, 12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91950⟩⟩, [4, 12], [5, 13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨86538, 0⟩⟩, [4, 12], [6, 14]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨101, 0⟩, ⟨95, 0⟩, ⟨98, 0⟩], ⟨173076, 0⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨99, 0⟩], ⟨101520, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19530⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨99, 0⟩], ⟨62460, 0⟩⟩, [8, 9], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨33, 0⟩], ⟨57168, 0⟩⟩, [8, 9], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨33, 0⟩, ⟨31, 0⟩, ⟨33, 0⟩], ⟨57168, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨32016, 0⟩⟩, [15, 18], [16, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [5, 5, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [9, 10, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [6, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [12, 13, 13, 14, 14, 14, 15, 15, 16, 16, 16], [13, 13, 14, 14, 14, 15, 15, 16, 16, 16], [0, 1, 1, 1, 3, 3, 16, 16, 16], [1, 1, 1, 3, 3, 16, 16, 16], [9, 10, 8, 8, 16, 16, 16], [6, 8, 8, 16, 16, 16], [8, 8, 16, 16, 16], [17, 16, 16, 16], [16, 16, 16], [18, 18], [17], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨15, by decide⟩],
    14134775254479536951368324269226004639675348095161877838343655954359255040⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0031_fast : w150D5Packet0031.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0031_checked : w150D5Packet0031.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0031_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0031_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0031) 96745881600000000 353055232 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0032 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6194, 6630, 7536, 8088, 14752], 12⟩, [⟨![534, 534, 660, 672, 1200], 1⟩, ⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![558, 558, 612, 672, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 60⟩, ⟨0, 34⟩, ⟨0, 26⟩, ⟨0, 47⟩], ⟨0, 98940⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 6996⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 35⟩], ⟨0, 25908⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩], ⟨13860, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 23⟩], ⟨0, 18912⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 26676⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩], ⟨0, 14112⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 34⟩], ⟨0, 23508⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9396⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 9324⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨27, by decide⟩],
    14134775254479536951368324269226004639675337953957075385328715623817019392⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0032_fast : w150D5Packet0032.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0032_checked : w150D5Packet0032.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0032_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0032_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0032) 96745881600000000 405175296 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0033 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7954, 8946, 9982, 10784, 19934], 16⟩, [⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 11, 3], ![0, 9, 12, 2, 3], ![0, 9, 12, 11, 3], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 13, 10, 11, 3], ![0, 13, 14, 6, 3], ![0, 13, 14, 11, 3], ![0, 15, 1, 2, 3], ![0, 15, 1, 6, 3], ![0, 15, 12, 2, 3], ![0, 15, 12, 11, 3], ![0, 15, 14, 6, 3], ![0, 15, 14, 11, 3]], [
      ⟨⟨![⟨156, 0⟩, ⟨13, 0⟩, ⟨190, 0⟩, ⟨169, 0⟩], ⟨318060, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨11, 0⟩, ⟨0, 34⟩], ⟨0, 9504⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨12, 0⟩, ⟨0, 21⟩], ⟨0, 108⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 16, 18, 19, 22], [6, 7, 8, 9, 10, 11, 14, 15, 17, 20, 21, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 6084⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 8⟩], ⟨9288, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨4, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨102924, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9396⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨234, 0⟩, ⟨13, 0⟩, ⟨268, 0⟩, ⟨13, 0⟩], ⟨300276, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩], ⟨0, 11028⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 1⟩, ⟨0, 19⟩, ⟨0, 1⟩], ⟨0, 22032⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 6996⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 37⟩], ⟨0, 26136⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 4⟩, ⟨0, 25⟩, ⟨0, 4⟩], ⟨0, 33036⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨0, 49⟩, ⟨0, 13⟩, ⟨0, 49⟩], ⟨0, 87912⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 55092⟩⟩, [10, 20], [11, 21]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨2, 0⟩, ⟨9, 0⟩, ⟨0, 12⟩], ⟨3204, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 2⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 17316⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5148⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 25⟩], ⟨0, 19140⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29484⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 49⟩], ⟨0, 33132⟩⟩, [20, 21], [22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 15, 15, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [15, 15, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [16, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [17, 3, 3, 18, 18, 19, 19, 19, 19, 19, 19], [3, 3, 18, 18, 19, 19, 19, 19, 19, 19], [14, 20, 20, 19, 19, 19, 19, 19, 19], [20, 20, 19, 19, 19, 19, 19, 19], [3, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19], [21, 3, 3, 22, 22], [3, 3, 22, 22], [16, 23, 23], [23, 23], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨2, by decide⟩],
    14134775254479536951368324269226004639675337953957075975623963032569249792⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0033_fast : w150D5Packet0033.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0033_checked : w150D5Packet0033.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0033_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0033_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0033) 96745881600000000 176722944 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0034 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7930, 7978, 9970, 10784, 20938], 16⟩, [⟨![459, 459, 660, 672, 1350], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![457, 457, 660, 676, 1350], 1⟩, ⟨![558, 558, 558, 676, 1250], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 11, 5, 4], ![0, 9, 11, 10, 4], ![0, 9, 11, 10, 12], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 14, 8, 5, 4], ![0, 14, 8, 7, 4], ![0, 14, 13, 10, 12], ![0, 14, 13, 15, 12], ![0, 14, 13, 7, 4], ![0, 14, 13, 10, 4], ![0, 14, 11, 5, 4], ![0, 14, 11, 10, 4], ![0, 14, 11, 10, 12]], [
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [0, 1, 2, 12], [3, 4, 5, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨5, 0⟩], ⟨0, 1116⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 21⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 38484⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5148⟩⟩, [0, 1, 2, 3, 4, 5], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨16, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨12744, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩], ⟨0, 34248⟩⟩, [4, 15], [5, 16]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 195⟩, ⟨0, 202⟩, ⟨0, 94⟩], ⟨0, 282780⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 4⟩], ⟨0, 11640⟩⟩, [6, 7], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 99⟩], ⟨0, 64692⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 6492⟩⟩, [6, 7, 8, 9, 10, 11], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 203⟩, ⟨0, 1⟩, ⟨0, 202⟩, ⟨0, 102⟩], ⟨0, 295500⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 101⟩, ⟨0, 49⟩], ⟨0, 144570⟩⟩, [9, 21], [10, 22]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2910⟩⟩, [9, 21], [11, 23]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 101⟩, ⟨0, 51⟩], ⟨0, 147750⟩⟩, [10, 22], [11, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 67⟩, ⟨0, 66⟩, ⟨132, 0⟩], ⟨13932, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 67⟩, ⟨0, 1⟩, ⟨0, 66⟩, ⟨0, 0⟩], ⟨0, 74772⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5148⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 66⟩, ⟨0, 33⟩], ⟨0, 95112⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨1, 0⟩], ⟨0, 3804⟩⟩, [15, 16], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 33⟩, ⟨0, 25⟩], ⟨0, 54186⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨33, 0⟩, ⟨0, 0⟩], ⟨37386, 0⟩⟩, [17, 18], [19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨6492, 0⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 33⟩, ⟨33, 0⟩], ⟨0, 15210⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨99, 0⟩], ⟨64692, 0⟩⟩, [19, 20], [21, 22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 6, 6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 12, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 14, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [15, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [2, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17, 17, 17, 17], [7, 18, 18, 19, 19, 20, 20, 20], [18, 18, 19, 19, 20, 20, 20], [21, 22, 22, 23, 23, 23], [22, 22, 23, 23, 23], [24, 25, 25, 25], [25, 25, 25], [13, 14], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨1, by decide⟩],
    14134775254479536951368324269226004639675337953957076012508443980733612032⟩,
  ⟨⟨⟨![5604, 5752, 5826, 6744, 12074], 10⟩, [⟨![576, 576, 576, 672, 1200], 1⟩, ⟨![1724, 1724, 1724, 2028, 3600], 3⟩, ⟨![562, 562, 562, 676, 1238], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 5856⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 19⟩], ⟨0, 12768⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 19⟩], ⟨0, 12768⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨5, by decide⟩],
    14134775254479536951368324269226004639672741805527656855787000746028826624⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0034_fast : w150D5Packet0034.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0034_checked : w150D5Packet0034.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0034_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0034_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0034) 96745881600000000 24269312 = true := by decide +kernel

end Goldbach.DS7.Finite

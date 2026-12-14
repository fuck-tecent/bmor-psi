import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data017
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data018

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data032 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0171 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5331, 6477, 7713, 8416, 11663], 11⟩, [⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 2, 6, 4], ![0, 7, 1, 3, 4], ![0, 7, 6, 3, 4], ![0, 8, 1, 2, 4], ![0, 8, 7, 1, 4], ![0, 8, 7, 6, 4], ![0, 8, 9, 2, 6], ![0, 8, 9, 10, 2], ![0, 8, 2, 6, 4]], [
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨0, 4⟩], ⟨90888, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 106⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 106⟩], ⟨0, 202428⟩⟩, [0], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 206856⟩⟩, [0], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 456⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 99000⟩⟩, [1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 92712⟩⟩, [1, 2, 3], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1572, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 18828⟩⟩, [4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 4⟩], ⟨4428, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 72738⟩⟩, [6], [9, 10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 106⟩], ⟨0, 115968⟩⟩, [6], [11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 14364⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 12540⟩⟩, [7, 8], [11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 32652⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨35796, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2], [3, 4, 5, 5, 6, 6, 6, 6, 6, 6], [7, 5, 5, 6, 6, 6, 6, 6, 6], [5, 5, 6, 6, 6, 6, 6, 6], [3, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8], [9, 9, 10, 10, 11], [3, 12, 12, 13], [12, 12, 13], [14, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨2, by decide⟩],
    14134775254479525966440240574482349561400655112841864947482404985474383872⟩,
  ⟨⟨⟨![2855, 3263, 4427, 4580, 6475], 6⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨4, by decide⟩],
    14134775254479525966440240574482349561400655112842016063209854615097966592⟩,
  ⟨⟨⟨![2654, 2858, 3539, 3641, 5308], 5⟩, [⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨5, by decide⟩],
    14134775254479525966440240574482349561400655102938344651628092461515014144⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0171_fast : w150D5Packet0171.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0171_checked : w150D5Packet0171.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0171_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0171_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0171) 96745881600000000 8517551232 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0172 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6655, 7291, 8963, 9792, 14099], 13⟩, [⟨![511, 511, 676, 786, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 692, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 8, 5, 3, 4], ![0, 8, 5, 6, 4], ![0, 8, 7, 3, 4], ![0, 8, 6, 7, 4], ![0, 8, 9, 7, 3], ![0, 8, 9, 10, 7], ![0, 11, 7, 2, 3], ![0, 11, 9, 7, 3], ![0, 11, 9, 10, 7], ![0, 11, 12, 2, 3], ![0, 11, 12, 9, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4056, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨99000, 0⟩⟩, [0, 1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨63, 0⟩, ⟨8, 0⟩, ⟨63, 0⟩], ⟨115224, 0⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨89064, 0⟩⟩, [0, 1, 2, 4, 5], [8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4056, 0⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨102, 0⟩], ⟨107856, 0⟩⟩, [3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 27684⟩⟩, [3, 6], [8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨8, 0⟩, ⟨63, 0⟩], ⟨115224, 0⟩⟩, [4, 5], [7]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 94⟩, ⟨0, 94⟩], ⟨0, 129252⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨102, 0⟩], ⟨107856, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 64626⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 24540⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 37620⟩⟩, [10], [13, 14]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨80172, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 149124⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34476⟩⟩, [13], [14]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6], [4, 1, 7, 3, 3, 8, 8, 8, 8, 8], [1, 7, 3, 3, 8, 8, 8, 8, 8], [9, 6, 6, 8, 8, 8, 8, 8], [10, 10, 8, 8, 8, 8, 8], [11, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8], [12, 12, 13, 13], [14, 15, 15], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨20, by decide⟩],
    14134775254479525966440240574482349561400655112841864965911134660674453504⟩,
  ⟨⟨⟨![3464, 3770, 5009, 5264, 7693], 7⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 5, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1242, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2484⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨0, by decide⟩],
    14134775254479525966440240574482349561400655112842016081638584290298036224⟩,
  ⟨⟨⟨![5086, 6302, 6910, 7366, 10336], 10⟩, [⟨![456, 660, 735, 735, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 7, 1, 5, 6], ![0, 8, 3, 4, 5], ![0, 8, 3, 5, 6], ![0, 8, 7, 5, 6], ![0, 8, 7, 9, 3], ![0, 8, 7, 3, 6]], [
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨58740, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨71724, 0⟩⟩, [0, 1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨61380, 0⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 59⟩, ⟨43, 0⟩, ⟨0, 59⟩], ⟨0, 50700⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨2232, 0⟩⟩, [4, 5], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 59⟩], ⟨0, 11760⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 8928⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2], [4, 4, 4, 4, 4], [3, 1, 5, 5], [1, 5, 5], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨9, by decide⟩],
    14134775254479525966440240574482349561398058954509077219385097538150334464⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0172_fast : w150D5Packet0172.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0172_checked : w150D5Packet0172.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0172_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0172_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0172) 96745881600000000 10122734784 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0173 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4418, 5650, 6108, 6784, 9440], 9⟩, [⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 3], ![0, 7, 8, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨37620, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨40260, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 92712⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 55092⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 89568⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨15, by decide⟩],
    14134775254479525966440240574482349561398058964412597533668139737309773824⟩,
  ⟨⟨⟨![8085, 9167, 10231, 10601, 15916], 15⟩, [⟨![617, 617, 676, 676, 1014], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![562, 562, 676, 684, 1116], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![566, 566, 676, 676, 1116], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 3], ![0, 1, 2, 7, 8], ![0, 1, 2, 8, 4], ![0, 1, 5, 2, 7], ![0, 9, 2, 3, 4], ![0, 9, 10, 2, 3], ![0, 9, 11, 2, 4], ![0, 9, 11, 12, 2], ![0, 13, 5, 2, 3], ![0, 13, 5, 6, 3], ![0, 13, 10, 2, 3], ![0, 14, 5, 2, 7], ![0, 14, 2, 7, 8], ![0, 14, 2, 8, 4], ![0, 14, 11, 8, 4], ![0, 14, 11, 2, 4], ![0, 14, 11, 12, 2]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 149⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 218952⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨145, 0⟩, ⟨149, 0⟩, ⟨98, 0⟩], ⟨287904, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [0], [5]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨153, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨150000, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 10, 11, 12]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩], ⟨44820, 0⟩⟩, [0, 1, 2, 3, 4, 5], [13]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨169, 0⟩, ⟨169, 0⟩, ⟨110, 0⟩], ⟨329280, 0⟩⟩, [0, 1, 2, 3, 4, 5], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 298⟩, ⟨0, 2695⟩, ⟨0, 196⟩], ⟨0, 2196180⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨157, 0⟩, ⟨157, 0⟩, ⟨106, 0⟩], ⟨308592, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨44820, 0⟩⟩, [1, 2, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 44820⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨63, 0⟩, ⟨55, 0⟩], ⟨89640, 0⟩⟩, [6], [8, 9]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 145⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 174132⟩⟩, [6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 161⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 125868⟩⟩, [6, 7, 8, 9], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨48264, 0⟩⟩, [6, 7, 8, 9], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨89640, 0⟩⟩, [7, 10, 11, 12], [8, 9, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩], ⟨0, 34476⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨161, 0⟩, ⟨161, 0⟩, ⟨161, 0⟩], ⟨353412, 0⟩⟩, [10, 11, 12], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [13], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨165, 0⟩, ⟨114, 0⟩, ⟨106, 0⟩], ⟨284460, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨169, 0⟩, ⟨118, 0⟩, ⟨110, 0⟩], ⟨294804, 0⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨10344, 0⟩⟩, [14, 15], [17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨59, 0⟩, ⟨0, 43⟩], ⟨20688, 0⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨24, 0⟩, ⟨67, 0⟩, ⟨0, 35⟩], ⟨41376, 0⟩⟩, [17], [18]⟩]⟩,
    [[0, 0, 1, 1, 2, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6], [7, 8, 8, 9, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6], [8, 8, 9, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6], [10, 11, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6], [11, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6], [3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6], [4, 12, 12, 13, 13, 13, 14, 15, 15, 15, 15, 15], [16, 16, 13, 13, 13, 14, 15, 15, 15, 15, 15], [9, 13, 13, 13, 14, 15, 15, 15, 15, 15], [13, 13, 13, 14, 15, 15, 15, 15, 15], [17, 18, 16, 19, 19, 19, 19, 19], [18, 16, 19, 19, 19, 19, 19], [16, 19, 19, 19, 19, 19], [20, 20, 20, 20, 20], [21, 22, 23, 23], [22, 23, 23], [24, 24], [25], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨13, by decide⟩],
    14134775254479525966440240574482349561398058954509077237813827213350404096⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0173_fast : w150D5Packet0173.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0173_checked : w150D5Packet0173.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0173_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0173_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0173) 96745881600000000 3436371744 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0174 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6304, 7128, 8136, 8742, 12890], 12⟩, [⟨![558, 558, 676, 786, 1022], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![562, 562, 676, 684, 1116], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 692, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 6], ![0, 1, 5, 2, 3], ![0, 1, 5, 7, 3], ![0, 1, 2, 6, 8], ![0, 1, 2, 8, 4], ![0, 9, 2, 6, 8], ![0, 9, 2, 8, 4], ![0, 9, 10, 6, 8], ![0, 9, 2, 3, 4], ![0, 11, 5, 2, 3], ![0, 11, 5, 7, 3], ![0, 11, 9, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 98⟩], ⟨0, 42552⟩⟩, [0], [2, 3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨98, 0⟩], ⟨111504, 0⟩⟩, [0], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 89160⟩⟩, [0, 1, 2, 3, 4, 5, 10, 11], [9, 12]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 94536⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 37620⟩⟩, [1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [4, 5]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨0, 102⟩, ⟨0, 2499⟩, ⟨0, 196⟩], ⟨0, 1843380⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨106, 0⟩], ⟨117792, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 48336⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨13860, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 100788⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 105252⟩⟩, [6, 7, 8], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 157704⟩⟩, [9], [10, 11, 12]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨54684, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 5, 5, 5], [6, 6, 7, 7, 3, 3, 3, 4, 5, 5, 5], [8, 9, 9, 3, 3, 3, 4, 5, 5, 5], [9, 9, 3, 3, 3, 4, 5, 5, 5], [6, 3, 3, 3, 4, 5, 5, 5], [3, 3, 3, 4, 5, 5, 5], [10, 11, 12, 13, 13, 13], [11, 12, 13, 13, 13], [12, 13, 13, 13], [14, 14, 14], [15, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨5, by decide⟩],
    14134775254479525966440240574482349561398058964412597552096869412509843456⟩,
  ⟨⟨⟨![5935, 6861, 8144, 8836, 13424], 12⟩, [⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![558, 558, 676, 684, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![511, 511, 676, 786, 1116], 1⟩, ⟨![558, 558, 676, 692, 1116], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 4, 6], ![0, 1, 5, 7, 6], ![0, 1, 8, 3, 4], ![0, 1, 8, 4, 6], ![0, 9, 8, 3, 4], ![0, 9, 8, 4, 6], ![0, 9, 10, 8, 6], ![0, 11, 10, 8, 6], ![0, 11, 1, 8, 6], ![0, 11, 1, 7, 6]], [
      ⟨⟨![⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 130332⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 37620⟩⟩, [0, 1, 4, 6], [2, 3, 5, 7]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨92712, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩], ⟨99000, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨89064, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 39444⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩, ⟨55, 0⟩], ⟨167952, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨30690, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 94032⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 128508⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [1, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [1, 4, 7, 7, 7], [4, 7, 7, 7], [7, 7, 7], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨17, by decide⟩],
    14134775254479525966440240574482306005257689232718541653384922642039963648⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0174_fast : w150D5Packet0174.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0174_checked : w150D5Packet0174.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0174_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0174_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0174) 96745881600000000 239413248 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0175 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8311, 9429, 11840, 12520, 19100], 17⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![558, 558, 676, 684, 1124], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![456, 660, 678, 678, 1128], 1⟩, ⟨![558, 558, 678, 678, 1128], 1⟩, ⟨![558, 558, 676, 680, 1128], 1⟩, ⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩, ⟨![456, 456, 780, 780, 1128], 1⟩, ⟨![456, 456, 774, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 7, 4], ![0, 1, 6, 3, 4], ![0, 1, 8, 5, 3], ![0, 1, 8, 6, 3], ![0, 9, 10, 1, 2], ![0, 9, 10, 11, 2], ![0, 9, 1, 2, 4], ![0, 9, 1, 7, 4], ![0, 9, 11, 2, 4], ![0, 9, 11, 12, 4], ![0, 13, 9, 7, 4], ![0, 13, 9, 12, 4], ![0, 13, 6, 7, 4], ![0, 13, 6, 3, 4], ![0, 13, 14, 12, 4], ![0, 13, 14, 3, 4], ![0, 15, 9, 10, 11], ![0, 15, 9, 11, 12], ![0, 15, 13, 9, 12], ![0, 15, 13, 14, 12], ![0, 15, 16, 13, 14]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨59, 0⟩], ⟨136620, 0⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 133476⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2484⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 133476⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 45624⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨59, 0⟩], ⟨138444, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 130332⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 42228⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩], ⟨2484, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 0⟩⟩, [6, 7, 18], [10, 11, 19]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 130332⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 43140⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨51, 0⟩, ⟨0, 102⟩, ⟨204, 0⟩], ⟨123036, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 126684⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 107⟩, ⟨0, 109⟩, ⟨0, 153⟩, ⟨0, 51⟩], ⟨0, 258840⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 2695⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨0, 2805⟩], ⟨0, 6676944⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨2805, 0⟩, ⟨2805, 0⟩, ⟨2499, 0⟩, ⟨2915, 0⟩], ⟨6813564, 0⟩⟩, [12, 13, 16], [14, 15, 17]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨0, 0⟩], ⟨0, 3193134⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 131904⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 2585⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨0, 2695⟩], ⟨0, 6540324⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 912⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨17, 0⟩], ⟨0, 16416⟩⟩, [18, 19], [22]⟩,
      ⟨⟨![⟨2707, 0⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨2499, 0⟩], ⟨0, 44688⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 50160⟩⟩, [20, 21], [22]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [8, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12], [9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12], [13, 14, 14, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12], [14, 14, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12], [15, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12], [11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12], [16, 17, 17, 18, 18, 19, 19, 19, 19, 19], [17, 17, 18, 18, 19, 19, 19, 19, 19], [20, 21, 21, 19, 19, 19, 19, 19], [21, 21, 19, 19, 19, 19, 19], [17, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19], [10, 22, 22, 23], [22, 22, 23], [24, 25], [25], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨2, by decide⟩],
    14134775254479525966440240574482306005257689232718692769112372271663546368⟩,
  ⟨⟨⟨![4104, 4888, 5424, 5440, 8944], 8⟩, [⟨![566, 566, 676, 676, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![562, 562, 676, 684, 1116], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 7, 1, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨34476, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨87240, 0⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨6, by decide⟩],
    14134775254479525966440240574482306005255093074385753925287615194715914240⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0175_fast : w150D5Packet0175.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0175_checked : w150D5Packet0175.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0175_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0175_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0175) 96745881600000000 2018055168 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0176 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5094, 6098, 6776, 6840, 11192], 10⟩, [⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩, ⟨![562, 562, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![558, 558, 676, 692, 1116], 1⟩, ⟨![558, 558, 676, 684, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 3], ![0, 9, 8, 2, 3], ![0, 9, 1, 2, 3], ![0, 9, 1, 3, 6]], [
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 6], [1, 2, 7]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 91800⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 119076⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨91800, 0⟩⟩, [5], [6, 7]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2], [3, 1, 1, 2, 2, 2], [1, 1, 2, 2, 2], [2, 4, 4, 4], [4, 4, 4], [5, 5], [0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨14, by decide⟩],
    14134775254479525966440240574482306005255093084289274239570657393875353600⟩,
  ⟨⟨⟨![6102, 7314, 8132, 8156, 13496], 12⟩, [⟨![560, 560, 676, 676, 1128], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![558, 558, 676, 684, 1124], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![558, 558, 678, 678, 1128], 1⟩, ⟨![558, 558, 676, 680, 1128], 1⟩, ⟨![456, 660, 678, 678, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 7, 1, 4, 5], ![0, 7, 1, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 10, 1, 6], ![0, 7, 10, 8, 6], ![0, 11, 1, 3, 4], ![0, 11, 7, 1, 4], ![0, 11, 7, 10, 1]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 25⟩], ⟨0, 44340⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 202⟩, ⟨0, 206⟩, ⟨51, 0⟩, ⟨0, 102⟩], ⟨0, 262956⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 101⟩, ⟨0, 103⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 148716⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [3, 4, 10], [7, 8, 11]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨28560, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 101⟩, ⟨0, 103⟩, ⟨0, 153⟩, ⟨0, 51⟩], ⟨0, 252144⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 67⟩, ⟨0, 69⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 99144⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [2, 2], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨26, by decide⟩],
    14134775254479525966440240574482306005255093084289425355298107023498936320⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0176_fast : w150D5Packet0176.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0176_checked : w150D5Packet0176.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0176_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0176_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0176) 96745881600000000 14532096 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0177 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7732, 8604, 11116, 11660, 18488], 16⟩, [⟨![456, 456, 780, 780, 1128], 1⟩, ⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![558, 558, 678, 678, 1128], 1⟩, ⟨![558, 558, 676, 680, 1128], 1⟩, ⟨![558, 558, 676, 676, 1132], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![456, 660, 678, 678, 1128], 1⟩, ⟨![456, 592, 676, 676, 1200], 1⟩, ⟨![456, 456, 744, 744, 1200], 1⟩, ⟨![456, 456, 702, 786, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩, ⟨![524, 524, 676, 676, 1200], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩, ⟨![456, 456, 774, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 2], ![0, 7, 8, 9, 10], ![0, 7, 8, 11, 10], ![0, 7, 9, 12, 10], ![0, 13, 1, 3, 4], ![0, 13, 1, 5, 3], ![0, 13, 7, 11, 10], ![0, 13, 7, 12, 10], ![0, 13, 14, 3, 4], ![0, 13, 14, 11, 4], ![0, 13, 14, 11, 10], ![0, 13, 7, 1, 4], ![0, 13, 7, 11, 4], ![0, 15, 9, 12, 10], ![0, 15, 13, 14, 10], ![0, 15, 13, 12, 10]], [
      ⟨⟨![⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨126072, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47496⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 63492⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨25608, 0⟩⟩, [0, 1, 2], [15, 16, 17]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨26, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨63036, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩], ⟨50160, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 148⟩, ⟨182, 0⟩, ⟨17, 0⟩, ⟨221, 0⟩], ⟨201144, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩], ⟨25116, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩], ⟨11832, 0⟩⟩, [3, 4, 5], [15, 16, 17]⟩,
      ⟨⟨![⟨70174, 0⟩, ⟨72930, 0⟩, ⟨72777, 0⟩, ⟨70278, 0⟩], ⟨176838324, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1157⟩, ⟨0, 1157⟩, ⟨0, 1130⟩, ⟨0, 689⟩], ⟨0, 2474004⟩⟩, [6, 7, 10], [8, 9, 12]⟩,
      ⟨⟨![⟨104, 0⟩, ⟨0, 2652⟩, ⟨0, 2499⟩, ⟨0, 0⟩], ⟨0, 3111108⟩⟩, [6, 7], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 1430⟩, ⟨0, 1430⟩, ⟨0, 1427⟩, ⟨0, 1378⟩], ⟨0, 3492060⟩⟩, [6, 7, 10], [11, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨52, 0⟩], ⟨42900, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 4675⟩, ⟨0, 715⟩, ⟨0, 688⟩, ⟨0, 247⟩], ⟨0, 3187140⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1105, 0⟩, ⟨169, 0⟩, ⟨196, 0⟩, ⟨637, 0⟩], ⟨1230684, 0⟩⟩, [8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨715, 0⟩, ⟨715, 0⟩, ⟨688, 0⟩, ⟨247, 0⟩], ⟨1381380, 0⟩⟩, [8, 9], [13, 14]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨0, 49⟩], ⟨0, 0⟩⟩, [10, 11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 715⟩, ⟨0, 715⟩, ⟨0, 688⟩, ⟨0, 247⟩], ⟨0, 1381380⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 715⟩, ⟨0, 2145⟩, ⟨0, 2064⟩, ⟨0, 741⟩], ⟨0, 3492060⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨64968, 0⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 64968⟩⟩, [16], [17]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13], [10, 10, 11, 11, 11, 12, 12, 13, 13, 13], [14, 15, 15, 15, 16, 16, 13, 13, 13], [15, 15, 15, 16, 16, 13, 13, 13], [12, 10, 17, 17, 13, 13, 13], [18, 17, 17, 13, 13, 13], [17, 17, 13, 13, 13], [19, 13, 13, 13], [13, 13, 13], [20, 20], [21], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨17, by decide⟩],
    14134775254479525966440240574482284227186206292657031113137496638498013184⟩,
  ⟨⟨⟨![4062, 4874, 5412, 5420, 9032], 8⟩, [⟨![560, 560, 676, 676, 1128], 1⟩, ⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![558, 558, 678, 678, 1128], 1⟩, ⟨![558, 558, 676, 680, 1128], 1⟩, ⟨![558, 558, 676, 676, 1132], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![456, 660, 678, 678, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 2], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨126072, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨28560, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨26, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨63036, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨21, by decide⟩],
    14134775254479525966440240574482284227183610144227763699323231390333403136⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0177_fast : w150D5Packet0177.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0177_checked : w150D5Packet0177.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0177_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0177_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0177) 96745881600000000 8076668928 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0178 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3729, 3891, 5502, 5916, 9762], 8⟩, [⟨![456, 456, 676, 676, 1336], 1⟩, ⟨![456, 456, 676, 786, 1226], 1⟩, ⟨![456, 456, 702, 786, 1200], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩, ⟨![456, 592, 676, 676, 1200], 1⟩, ⟨![456, 456, 744, 744, 1200], 1⟩, ⟨![524, 524, 676, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 13⟩], ⟨78552, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 13⟩], ⟨78552, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩], ⟨50160, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨3, by decide⟩],
    14134775254479525966440240574482273338150464822626200285150058821915246592⟩,
  ⟨⟨⟨![4005, 4719, 6084, 6894, 7098], 8⟩, [⟨![456, 558, 786, 900, 900], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![558, 558, 786, 849, 849], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![456, 660, 786, 849, 849], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4842⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨7, by decide⟩],
    14134775254479525966440217190456762052955486165707528355354872854188392448⟩,
  ⟨⟨⟨![5424, 5768, 6336, 7310, 7562], 9⟩, [⟨![660, 660, 676, 802, 802], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![566, 566, 676, 896, 896], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![621, 621, 676, 786, 896], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 1, 5, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨0, 94⟩, ⟨0, 39⟩, ⟨0, 78⟩], ⟨0, 140400⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨98964, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 20718⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨94, 0⟩, ⟨39, 0⟩, ⟨78, 0⟩], ⟨140400, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨0, 39⟩, ⟨0, 78⟩], ⟨0, 67800⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨13, by decide⟩],
    14134775254479525966440217190456762052952890017278204273142799976141684736⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0178_fast : w150D5Packet0178.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0178_checked : w150D5Packet0178.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0178_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0178_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0178) 96745881600000000 11582898912 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0179 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6705, 7515, 8552, 9872, 10556], 12⟩, [⟨![619, 619, 676, 786, 900], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![566, 566, 676, 896, 896], 1⟩, ⟨![621, 621, 676, 786, 896], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![564, 564, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 3], ![0, 7, 8, 9, 3], ![0, 10, 1, 2, 3], ![0, 10, 1, 5, 3], ![0, 10, 11, 5, 3], ![0, 10, 11, 9, 3], ![0, 10, 8, 2, 3], ![0, 10, 8, 9, 3]], [
      ⟨⟨![⟨2255, 0⟩, ⟨2035, 0⟩, ⟨0, 78⟩, ⟨2255, 0⟩], ⟨4375212, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 41⟩], ⟨0, 80508⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 53⟩], ⟨0, 108396⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2255, 0⟩, ⟨2035, 0⟩, ⟨0, 78⟩, ⟨2067, 0⟩], ⟨4227444, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨0, 8148⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩], ⟨0, 146928⟩⟩, [4, 6, 7, 10], [5, 8, 9, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨94, 0⟩], ⟨73884, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 45⟩], ⟨0, 60252⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 46⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 126900⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨55, 0⟩, ⟨0, 41⟩], ⟨73044, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 5, 5, 7, 7], [5, 5, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨3, by decide⟩],
    14134775254479525966440217190456762052952890017278279831006521492418592768⟩,
  ⟨⟨⟨![8373, 9831, 11712, 13622, 14062], 16⟩, [⟨![562, 562, 676, 900, 900], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![566, 566, 676, 896, 896], 1⟩, ⟨![564, 564, 676, 896, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![456, 660, 786, 849, 849], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![558, 558, 786, 849, 849], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 1, 6, 7], ![0, 9, 1, 8, 7], ![0, 9, 10, 6, 7], ![0, 9, 10, 11, 6], ![0, 9, 12, 1, 6], ![0, 9, 12, 11, 6], ![0, 9, 12, 13, 11], ![0, 9, 14, 13, 11], ![0, 9, 14, 10, 11], ![0, 15, 8, 5, 4], ![0, 15, 8, 7, 4], ![0, 15, 9, 8, 7], ![0, 15, 9, 10, 7], ![0, 15, 9, 14, 10]], [
      ⟨⟨![⟨47, 0⟩, ⟨49, 0⟩, ⟨48, 0⟩, ⟨96, 0⟩], ⟨172800, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 55⟩], ⟨0, 109968⟩⟩, [0, 1, 4, 15], [2, 3, 5, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨2734, 0⟩, ⟨2695, 0⟩], ⟨4335504, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨57, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [0, 1, 2, 3, 4, 5, 15, 16], [6, 7, 8, 9, 10, 11, 17, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [0, 1, 2, 3, 4, 5, 15, 16], [12, 13, 14, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨78348, 0⟩⟩, [0, 1, 2, 3, 4, 5], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨2736, 0⟩, ⟨2640, 0⟩], ⟨4225536, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨51, 0⟩, ⟨944, 0⟩, ⟨944, 0⟩], ⟨1523712, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨15015, 0⟩, ⟨58905, 0⟩, ⟨0, 36684⟩, ⟨2860, 0⟩], ⟨19318656, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1155⟩, ⟨0, 1155⟩, ⟨0, 186⟩, ⟨0, 220⟩], ⟨0, 1621956⟩⟩, [6, 7, 10, 17], [8, 9, 11, 18]⟩,
      ⟨⟨![⟨1155, 0⟩, ⟨0, 1155⟩, ⟨3876, 0⟩, ⟨3740, 0⟩], ⟨5986176, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 64524⟩⟩, [6, 7, 8, 9, 10, 11, 17, 18], [12, 13, 14, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 2214⟩⟩, [6, 7, 8, 9, 10, 11], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 440⟩, ⟨0, 495⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨0, 513978⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨10800, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 10800⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨49, 0⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨42924, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5], [8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12], [9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12], [13, 14, 14, 11, 11, 11, 12, 12, 12, 12, 12], [14, 14, 11, 11, 11, 12, 12, 12, 12, 12], [9, 11, 11, 11, 12, 12, 12, 12, 12], [11, 11, 11, 12, 12, 12, 12, 12], [15, 15, 16, 16, 16, 16, 16], [17, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16], [1, 3, 3, 4], [3, 3, 4], [9, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨7, by decide⟩],
    14134775254479525966440217190456762052952890017278260941540607606023782400⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0179_fast : w150D5Packet0179.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0179_checked : w150D5Packet0179.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0179_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0179_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0179) 96745881600000000 17373962016 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0180 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5982, 7002, 9024, 10320, 10872], 12⟩, [⟨![456, 660, 786, 798, 900], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![456, 558, 786, 900, 900], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 5, 4], ![0, 11, 8, 3, 4], ![0, 11, 8, 9, 4], ![0, 11, 1, 3, 4]], [
      ⟨⟨![⟨20, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47928, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨49500, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 3600⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45696⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1242⟩⟩, [3, 5, 6, 9], [4, 7, 8, 10]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨49296, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨44328, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 42096⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨46812, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3600, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 4, 4, 7, 7, 7], [4, 4, 7, 7, 7], [8, 7, 7, 7], [7, 7, 7], [4, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨0, by decide⟩],
    14134775254479525966440217190456413603811759124720941859756862723539861504⟩,
  ⟨⟨⟨![7951, 9261, 11508, 14344, 14536], 16⟩, [⟨![456, 656, 676, 900, 912], 1⟩, ⟨![456, 558, 786, 900, 900], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 2, 3], ![0, 9, 11, 5, 4], ![0, 9, 11, 12, 4], ![0, 13, 1, 2, 3], ![0, 13, 1, 6, 3], ![0, 13, 10, 2, 3], ![0, 14, 8, 5, 4], ![0, 14, 8, 7, 4], ![0, 14, 15, 7, 4], ![0, 14, 15, 12, 4], ![0, 14, 11, 5, 4], ![0, 14, 11, 12, 4]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨51, 0⟩], ⟨140184, 0⟩⟩, [0, 2, 3, 6], [1, 4, 5, 7]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨0, 51⟩], ⟨42912, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨91548, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 53⟩, ⟨0, 50⟩, ⟨0, 0⟩], ⟨0, 90000⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 94284⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1548, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [9, 10, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 16212⟩⟩, [4, 14], [5, 15]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨11, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩], ⟨15720, 0⟩⟩, [6, 7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨55800, 0⟩⟩, [6, 7, 8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨59808, 0⟩⟩, [8, 11, 12, 13], [9, 10, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 3828⟩⟩, [9, 14, 15, 18], [10, 16, 17, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 17124⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 28572⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 32652⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨81288, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 0, 0, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 4, 5, 5, 7, 7, 7, 8, 8, 8, 8, 8, 8], [4, 5, 5, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 9, 7, 7, 7, 8, 8, 8, 8, 8, 8], [10, 7, 7, 7, 8, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8, 8], [11, 12, 9, 9, 9, 9, 9, 9], [12, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9], [6, 10, 10, 13, 13], [10, 10, 13, 13], [13, 14, 14], [14, 14], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨20, by decide⟩],
    14134775254479525966440217190456413603811759134624462174039904922699300864⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0180_fast : w150D5Packet0180.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0180_checked : w150D5Packet0180.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0180_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0180_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0180) 96745881600000000 3387472896 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0181 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8520, 9880, 11272, 13424, 14504], 16⟩, [⟨![619, 619, 676, 786, 900], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![613, 613, 676, 786, 912], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![564, 564, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 1, 2, 3], ![0, 7, 8, 9, 2], ![0, 7, 8, 1, 2], ![0, 7, 10, 9, 2], ![0, 7, 10, 2, 3], ![0, 7, 10, 11, 3], ![0, 12, 9, 2, 5], ![0, 12, 9, 13, 5], ![0, 12, 1, 2, 5], ![0, 12, 1, 6, 5], ![0, 12, 8, 9, 2], ![0, 12, 8, 1, 2], ![0, 14, 9, 2, 5], ![0, 14, 9, 13, 5], ![0, 14, 2, 3, 4], ![0, 14, 2, 5, 4], ![0, 14, 15, 3, 4], ![0, 14, 15, 11, 3], ![0, 14, 10, 9, 2], ![0, 14, 10, 2, 3], ![0, 14, 10, 11, 3]], [
      ⟨⟨![⟨0, 2581⟩, ⟨0, 2809⟩, ⟨0, 2581⟩, ⟨0, 2793⟩], ⟨0, 7276464⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2581⟩, ⟨0, 2809⟩, ⟨0, 5488⟩, ⟨0, 2793⟩], ⟨0, 9241596⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨155, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨149040, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [0, 1, 2, 3], [4, 5, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨112, 0⟩, ⟨57, 0⟩], ⟨188604, 0⟩⟩, [0, 1, 2, 3], [6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 53⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 118128⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨0, 8148⟩⟩, [3, 4, 5, 6, 7, 8], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨4, 0⟩], ⟨0, 31332⟩⟩, [4, 9, 10, 13], [5, 11, 12, 14]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩, ⟨61, 0⟩], ⟨157272, 0⟩⟩, [4, 5, 9, 10, 11, 12, 13, 14], [6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨47472, 0⟩⟩, [6, 15, 16, 21], [7, 17, 18, 22]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩], ⟨153216, 0⟩⟩, [6, 15, 16, 21], [8, 19, 20, 23]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨57, 0⟩], ⟨150072, 0⟩⟩, [7, 17, 18, 22], [8, 19, 20, 23]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨102, 0⟩, ⟨0, 8⟩], ⟨62664, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 149124⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨0, 102⟩, ⟨0, 2499⟩, ⟨196, 0⟩], ⟨0, 1535268⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 98⟩], ⟨0, 111504⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [15, 16], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 897⟩, ⟨0, 973⟩, ⟨0, 935⟩, ⟨0, 969⟩], ⟨0, 2551224⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨70, 0⟩, ⟨51, 0⟩, ⟨19, 0⟩], ⟨112548, 0⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨50, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨132300, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨55, 0⟩, ⟨0, 41⟩], ⟨73044, 0⟩⟩, [19, 20], [21, 22, 23]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 7, 7, 13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8], [14, 15, 15, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 15, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8], [16, 9, 9, 10, 10, 17, 17, 17], [9, 9, 10, 10, 17, 17, 17], [18, 11, 11, 19, 19, 19], [11, 11, 19, 19, 19], [20, 21, 21, 21], [21, 21, 21], [9, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨3, by decide⟩],
    14134775254479525966440217190456413603809162976291693335408511361770061824⟩,
  ⟨⟨⟨![4080, 4880, 5424, 7136, 7280], 8⟩, [⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨91800, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨100, 0⟩, ⟨49, 0⟩], ⟨168828, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨134352, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨7, by decide⟩],
    14134775254479525966440217190456413603809162986195213649691553560929501184⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0181_fast : w150D5Packet0181.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0181_checked : w150D5Packet0181.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0181_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0181_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0181) 96745881600000000 3373286400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0182 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8172, 9764, 11508, 13700, 14456], 16⟩, [⟨![456, 660, 786, 798, 900], 1⟩, ⟨![564, 564, 676, 896, 900], 1⟩, ⟨![562, 562, 676, 900, 900], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 5, 3], ![0, 2, 7, 8, 9], ![0, 2, 7, 10, 9], ![0, 2, 10, 3, 4], ![0, 2, 10, 9, 4], ![0, 2, 5, 7, 10], ![0, 2, 5, 10, 3], ![0, 11, 1, 2, 4], ![0, 11, 2, 8, 9], ![0, 11, 2, 9, 4], ![0, 11, 12, 1, 4], ![0, 11, 12, 9, 4], ![0, 11, 12, 13, 9], ![0, 12, 1, 3, 4], ![0, 12, 1, 6, 3], ![0, 12, 10, 3, 4], ![0, 12, 10, 9, 4], ![0, 12, 14, 10, 9], ![0, 12, 14, 13, 9], ![0, 12, 15, 6, 3], ![0, 12, 15, 10, 3], ![0, 12, 15, 14, 10]], [
      ⟨⟨![⟨2640, 0⟩, ⟨2750, 0⟩, ⟨2593, 0⟩, ⟨2695, 0⟩], ⟨7207548, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1320, 0⟩, ⟨1375, 0⟩, ⟨96, 0⟩, ⟨0, 0⟩], ⟨1584876, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 64524⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨68952, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 82404⟩⟩, [0, 1, 2, 9], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 34476⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 30⟩, ⟨0, 34⟩], ⟨0, 27276⟩⟩, [3, 4, 7, 10], [5, 6, 8, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3600, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 23124⟩⟩, [3, 4, 5, 6, 7, 8, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 64⟩, ⟨735, 0⟩, ⟨833, 0⟩], ⟨1155516, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26724⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩, ⟨0, 55⟩], ⟨0, 146928⟩⟩, [12, 15, 16, 21], [13, 17, 18, 22]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 143784⟩⟩, [12, 15, 16, 21], [14, 19, 20, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 44328⟩⟩, [13, 17, 18, 22], [14, 19, 20, 23]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨25, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨52788, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 392⟩, ⟨0, 440⟩], ⟨0, 622932⟩⟩, [15, 16], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 897⟩, ⟨0, 973⟩, ⟨0, 255⟩, ⟨0, 289⟩], ⟨0, 1482264⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨35, 0⟩, ⟨0, 120⟩, ⟨0, 136⟩], ⟨0, 172452⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 9⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 8802⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [19, 20], [21, 22, 23]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 11, 11, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 11, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [2, 2, 4, 4, 4, 12, 12, 12, 12, 12, 12, 12, 12, 12], [6, 9, 9, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12], [9, 9, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 14, 12, 12, 12, 12, 12, 12, 12, 12, 12], [15, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12], [16, 13, 13, 14, 14, 17, 17, 17], [13, 13, 14, 14, 17, 17, 17], [18, 15, 15, 19, 19, 19], [15, 15, 19, 19, 19], [20, 21, 21, 21], [21, 21, 21], [13, 14], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨7, by decide⟩],
    14134775254479525966440217190456413603809162976291674445942597475375251456⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0182_fast : w150D5Packet0182.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0182_checked : w150D5Packet0182.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0182_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0182_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0182) 96745881600000000 438841344 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0183 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6108, 7316, 8144, 10760, 10872], 12⟩, [⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![562, 562, 676, 900, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 8, 9, 2], ![0, 7, 8, 2, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 9, 2, 3], ![0, 7, 9, 10, 3], ![0, 11, 6, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 10, 3]], [
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 5], [1, 6]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 91800⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8], [2, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4944, 0⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨80172, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 3828⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 147⟩, ⟨0, 98⟩], ⟨0, 244896⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3828, 0⟩⟩, [5, 6, 10], [7, 8, 11]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨0, 26724⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 1, 1, 1], [5, 5, 6, 6, 1, 1, 1], [0, 7, 7, 1, 1, 1], [7, 7, 1, 1, 1], [8, 1, 1, 1], [1, 1, 1], [2, 2], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨19, by decide⟩],
    14134775254479525966440217190456413603809162986195194760225639674534690816⟩,
  ⟨⟨⟨![3549, 4059, 5196, 5706, 6690], 7⟩, [⟨![558, 558, 786, 786, 912], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 5, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 228⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨22, by decide⟩],
    14134775254479525966440217190456239379239895604227667501423771544610406400⟩,
  ⟨⟨⟨![5070, 5682, 7004, 8512, 9732], 10⟩, [⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 2, 3, 4], ![0, 6, 2, 5, 4], ![0, 6, 7, 5, 4], ![0, 6, 7, 8, 5], ![0, 6, 8, 2, 5], ![0, 6, 8, 9, 2]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 85512⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 95856⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 93624⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 95856⟩⟩, [2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 95856⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 3, 3, 4, 4], [3, 3, 4, 4], [4, 5, 5], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨6, by decide⟩],
    14134775254479525966440217190456239379239895614131187815706813743769845760⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0183_fast : w150D5Packet0183.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0183_checked : w150D5Packet0183.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0183_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0183_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0183) 96745881600000000 12925165248 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0184 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3954, 4566, 6084, 6696, 7500], 8⟩, [⟨![558, 558, 786, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 4], ![0, 5, 3, 7, 6], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1344⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1572, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨10, by decide⟩],
    14134775254479525966440217190456239379239895604227648611957857658215596032⟩,
  ⟨⟨⟨![9215, 10317, 13838, 16796, 18234], 19⟩, [⟨![456, 456, 786, 900, 1002], 1⟩, ⟨![456, 456, 786, 888, 1014], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩, ⟨![456, 456, 774, 900, 1014], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![456, 656, 676, 900, 912], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 5], ![0, 1, 6, 7, 5], ![0, 1, 8, 6, 7], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 9, 10, 2, 4], ![0, 9, 10, 4, 11], ![0, 9, 3, 12, 11], ![0, 9, 3, 4, 11], ![0, 3, 4, 13, 11], ![0, 3, 13, 12, 11], ![0, 3, 13, 14, 12], ![0, 15, 6, 2, 5], ![0, 15, 6, 7, 5], ![0, 15, 9, 2, 5], ![0, 15, 9, 10, 2], ![0, 15, 16, 7, 5], ![0, 15, 16, 9, 5], ![0, 15, 9, 10, 11], ![0, 15, 9, 12, 11], ![0, 15, 13, 12, 11], ![0, 15, 13, 14, 12], ![0, 15, 16, 9, 12], ![0, 15, 16, 14, 12], ![0, 15, 16, 17, 14], ![0, 15, 18, 13, 14], ![0, 15, 18, 17, 14]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 40086⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 90246⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 30690⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨45990, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨47562, 0⟩⟩, [0, 1, 2, 3, 4], [11, 12, 13]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨138174, 0⟩⟩, [0, 1, 2, 3, 4], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2598, 0⟩⟩, [0, 1, 2, 3, 4], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 2585⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨0, 0⟩], ⟨0, 4422054⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 88674⟩⟩, [2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2090⟩, ⟨0, 1904⟩, ⟨0, 935⟩], ⟨0, 3291084⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨37326, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨1045, 0⟩, ⟨1045, 0⟩, ⟨1904, 0⟩, ⟨935, 0⟩], ⟨3291084, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨36, 0⟩, ⟨17, 0⟩], ⟨60924, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨55, 0⟩], ⟨47928, 0⟩⟩, [5, 6, 7, 8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨74652, 0⟩⟩, [5, 6, 7, 8, 9, 10], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨1045, 0⟩, ⟨969, 0⟩, ⟨1836, 0⟩, ⟨867, 0⟩], ⟨3141780, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 1083⟩, ⟨0, 1007⟩, ⟨0, 1904⟩, ⟨0, 935⟩], ⟨0, 3291084⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨34200, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 106⟩, ⟨0, 0⟩], ⟨0, 133476⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨18696, 0⟩⟩, [11, 12, 13], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨2, 0⟩, ⟨36, 0⟩, ⟨17, 0⟩], ⟨60924, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨47724, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨40, 0⟩, ⟨0, 539⟩], ⟨0, 433596⟩⟩, [14, 15, 18], [16, 17, 19]⟩,
      ⟨⟨![⟨1661, 0⟩, ⟨539, 0⟩, ⟨980, 0⟩, ⟨1100, 0⟩], ⟨2763480, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨20, 0⟩, ⟨11, 0⟩], ⟨35652, 0⟩⟩, [14, 15, 16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨22, 0⟩, ⟨40, 0⟩, ⟨0, 539⟩], ⟨0, 443628⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 11⟩, ⟨0, 20⟩, ⟨550, 0⟩], ⟨479280, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨191, 0⟩, ⟨187, 0⟩, ⟨340, 0⟩, ⟨289, 0⟩], ⟨699708, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨20, 0⟩, ⟨17, 0⟩], ⟨41052, 0⟩⟩, [20, 21, 24], [22, 23, 25]⟩,
      ⟨⟨![⟨193, 0⟩, ⟨187, 0⟩, ⟨340, 0⟩, ⟨340, 0⟩], ⟨746520, 0⟩⟩, [20, 21], [24, 25, 26]⟩,
      ⟨⟨![⟨209, 0⟩, ⟨209, 0⟩, ⟨380, 0⟩, ⟨374, 0⟩], ⟨825888, 0⟩⟩, [20, 21, 24], [26, 27, 28]⟩,
      ⟨⟨![⟨40, 0⟩, ⟨22, 0⟩, ⟨40, 0⟩, ⟨187, 0⟩], ⟨228012, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨11, 0⟩, ⟨20, 0⟩, ⟨170, 0⟩], ⟨186960, 0⟩⟩, [22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨40, 0⟩, ⟨187, 0⟩], ⟨219804, 0⟩⟩, [22, 23, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨11, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩], ⟨15720, 0⟩⟩, [24, 25, 26], [27, 28]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17124, 0⟩⟩, [27], [28]⟩]⟩,
    [[0, 1, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [11, 15, 15, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 15, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [16, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [21, 22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24], [22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24], [25, 26, 26, 24, 24, 24, 24, 24, 24, 24, 24, 24], [26, 26, 24, 24, 24, 24, 24, 24, 24, 24, 24], [22, 24, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24, 24], [27, 28, 28, 29, 29, 29, 30, 30], [28, 28, 29, 29, 29, 30, 30], [31, 32, 32, 32, 33, 33], [32, 32, 32, 33, 33], [28, 30, 34, 34], [33, 34, 34], [34, 34], [35], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨5, by decide⟩],
    14134775254479525966440217190456239379239895614131168926240899857375035392⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0184_fast : w150D5Packet0184.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0184_checked : w150D5Packet0184.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0184_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0184_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0184) 96745881600000000 21916409472 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0185 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2382, 3096, 3624, 4032, 4866], 5⟩, [⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨6, by decide⟩],
    14134775254479525966440217190456239379239895604227667796570550824056389632⟩,
  ⟨⟨⟨![3852, 4872, 5542, 6626, 7908], 8⟩, [⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 2]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 83688⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 94032⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 95856⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨10, by decide⟩],
    14134775254479525966440217190456239379239895614131188110853593023215828992⟩,
  ⟨⟨⟨![5919, 6617, 7680, 9058, 10326], 11⟩, [⟨![613, 613, 676, 786, 912], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 2, 5, 6], ![0, 7, 1, 3, 4], ![0, 7, 8, 1, 4], ![0, 9, 1, 5, 4], ![0, 9, 1, 5, 6], ![0, 9, 8, 1, 4], ![0, 9, 10, 1, 6]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 2⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 45228⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 45228⟩⟩, [0, 1, 5], [2, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨42084, 0⟩⟩, [0, 1, 2, 5, 6], [3, 4, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨47, 0⟩, ⟨0, 55⟩, ⟨0, 102⟩], ⟨0, 122256⟩⟩, [0, 1, 2], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨47, 0⟩, ⟨0, 110⟩, ⟨0, 110⟩], ⟨0, 170628⟩⟩, [3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 102⟩], ⟨0, 122256⟩⟩, [5, 6], [8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 85314⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 3, 3], [1, 2, 2, 3, 3, 3, 3], [2, 2, 3, 3, 3, 3], [4, 5, 5, 5, 5], [5, 5, 5, 5], [1, 2, 6], [2, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨2, by decide⟩],
    14134775254479525966440217190456239379237299455798400087609506296445796352⟩,
  ⟨⟨⟨![4732, 5336, 6108, 7714, 8510], 9⟩, [⟨![558, 558, 676, 896, 912], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 2, 3, 6], ![0, 7, 1, 3, 4], ![0, 7, 1, 3, 6], ![0, 7, 8, 1, 6]], [
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨45228, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 45228⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 99912⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 53⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 99912⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [1, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨8, by decide⟩],
    14134775254479525966440217190456239379237299465701920401892548495605235712⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0185_fast : w150D5Packet0185.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0185_checked : w150D5Packet0185.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0185_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0185_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0185) 96745881600000000 13773270720 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0186 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5106, 6212, 6894, 8068, 9720], 10⟩, [⟨![566, 660, 676, 786, 912], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 6], ![0, 1, 3, 7, 6], ![0, 1, 3, 7, 4], ![0, 8, 5, 3, 6], ![0, 9, 2, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨40260, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨98, 0⟩], ⟨114144, 0⟩⟩, [0], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨42084, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 18828⟩⟩, [0, 1, 2, 3], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨4, 0⟩], ⟨0, 33972⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 37116⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 59088⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 3], [4, 4, 2, 3], [5, 2, 3], [2, 3], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨14, by decide⟩],
    14134775254479525966440217190456239379237299455798400382756285575891779584⟩,
  ⟨⟨⟨![4988, 6204, 6784, 8194, 9830], 10⟩, [⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 6], ![0, 1, 3, 7, 6], ![0, 1, 3, 7, 4], ![0, 8, 2, 3, 4], ![0, 9, 3, 7, 6], ![0, 9, 3, 7, 4], ![0, 9, 8, 3, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨47460, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨102, 0⟩, ⟨149, 0⟩, ⟨98, 0⟩], ⟨290544, 0⟩⟩, [0], [2, 3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 99912⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 83688⟩⟩, [0, 1, 2, 3], [5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 26772⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 37116⟩⟩, [2, 5], [3, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 91800⟩⟩, [5, 6], [7]⟩]⟩,
    [[0, 1, 1, 2, 3, 3, 3], [4, 4, 2, 3, 3, 3], [5, 2, 3, 3, 3], [2, 3, 3, 3], [6, 6, 6], [5, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨22, by decide⟩],
    14134775254479525966440217190456239379237299465701920697039327775051218944⟩,
  ⟨⟨⟨![2806, 2814, 3388, 3934, 5058], 5⟩, [⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨23, by decide⟩],
    14134775254479525966440217190456239379237299455798400401185015251091849216⟩,
  ⟨⟨⟨![2798, 2806, 3388, 3942, 5066], 5⟩, [⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨24, by decide⟩],
    14134775254479525966440217190456239379237299465701920715468057450251288576⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0186_fast : w150D5Packet0186.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0186_checked : w150D5Packet0186.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0186_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0186_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0186) 96745881600000000 3508679040 = true := by decide +kernel

end Goldbach.DS7.Finite

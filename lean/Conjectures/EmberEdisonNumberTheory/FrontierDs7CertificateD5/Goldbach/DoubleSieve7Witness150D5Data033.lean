import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data018
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data019

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data033 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0187 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4461, 4665, 6379, 7514, 9381], 9⟩, [⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 6, 1, 2], ![0, 5, 6, 7, 1], ![0, 8, 5, 6, 7]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3372, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨4, 0⟩], ⟨0, 27276⟩⟩, [0], [4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨106, 0⟩], ⟨182316, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 40764⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨106, 0⟩], ⟨182316, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 3], [4, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨29, by decide⟩],
    14134775254479525966440217190456152266953963853884541191807311211107713024⟩,
  ⟨⟨⟨![2382, 2484, 3777, 4032, 5325], 5⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨0, by decide⟩],
    14134775254479525966440217190456152266953963853884692307534760840731295744⟩,
  ⟨⟨⟨![5167, 5469, 7872, 9636, 11456], 11⟩, [⟨![456, 456, 676, 900, 1112], 1⟩, ⟨![456, 456, 786, 888, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![456, 456, 774, 900, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 2], ![0, 8, 1, 2, 3], ![0, 8, 9, 6, 7], ![0, 8, 9, 10, 7], ![0, 8, 6, 2, 3], ![0, 8, 6, 7, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨103716, 0⟩⟩, [0], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨15684, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨82200, 0⟩⟩, [1, 2, 3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨15684, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [4], [7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨47724, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 47724⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨112, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨97884, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1], [2, 2, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3], [5, 5, 6, 6], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨9, by decide⟩],
    14134775254479525966440217190456152266953963853884522302341397324712902656⟩,
  ⟨⟨⟨![2331, 2433, 3828, 4134, 5274], 5⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![456, 456, 786, 888, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨10, by decide⟩],
    14134775254479525966440217190456152266953963853884673418068846954336485376⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0187_fast : w150D5Packet0187.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0187_checked : w150D5Packet0187.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0187_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0187_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0187) 96745881600000000 8800596096 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0188 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6277, 7321, 8989, 10556, 13657], 13⟩, [⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4], ![0, 5, 6, 7, 1], ![0, 5, 6, 8, 7], ![0, 9, 6, 7, 1], ![0, 9, 6, 8, 7], ![0, 9, 10, 8, 7], ![0, 11, 5, 3, 4], ![0, 11, 5, 6, 4], ![0, 11, 5, 6, 8], ![0, 11, 2, 3, 4], ![0, 11, 12, 6, 8]], [
      ⟨⟨![⟨106, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨106, 0⟩], ⟨202428, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨139086, 0⟩⟩, [0], [5, 6, 7]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 18828⟩⟩, [0], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨199284, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨197460, 0⟩⟩, [1], [3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨134118, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 206856⟩⟩, [1, 2, 3, 4], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨174204, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 32652⟩⟩, [3, 9], [4, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨101466, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨99642, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 129654⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 7572⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 9396⟩⟩, [8], [10]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 4⟩], ⟨4428, 0⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 72738⟩⟩, [8, 9, 10], [12]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 14364⟩⟩, [11], [12]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2], [3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [7, 7, 5, 5, 5, 6, 6, 6, 6, 6], [8, 5, 5, 5, 6, 6, 6, 6, 6], [5, 5, 5, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11], [10, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11], [12, 13, 14, 15], [8, 14, 15], [14, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨2, by decide⟩],
    14134775254479525966440217190456152266953963853884541486954090490553696256⟩,
  ⟨⟨⟨![2331, 2535, 3675, 4032, 5427], 5⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨3, by decide⟩],
    14134775254479525966440217190456152266953963853884692602681540120177278976⟩,
  ⟨⟨⟨![5573, 5801, 7527, 8866, 11833], 11⟩, [⟨![511, 511, 676, 786, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![558, 558, 676, 786, 1022], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 8], ![0, 9, 2, 3, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 6, 4], ![0, 9, 10, 6, 7], ![0, 9, 6, 7, 8]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨89064, 0⟩⟩, [0, 2], [1, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨63, 0⟩, ⟨8, 0⟩, ⟨63, 0⟩], ⟨115224, 0⟩⟩, [0], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨39, 0⟩, ⟨94, 0⟩, ⟨94, 0⟩], ⟨129252, 0⟩⟩, [1], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨8, 0⟩, ⟨63, 0⟩], ⟨115224, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨8, 0⟩, ⟨59, 0⟩], ⟨112080, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨102144, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 64626⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 24540⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2], [3, 3, 3, 0], [4, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨10, by decide⟩],
    14134775254479525966440217190456152266953963853884541505382820165753765888⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0188_fast : w150D5Packet0188.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0188_checked : w150D5Packet0188.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0188_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0188_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0188) 96745881600000000 10621759200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0189 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2382, 2484, 3573, 4032, 5529], 5⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨11, by decide⟩],
    14134775254479525966440217190456152266953963853884692621110269795377348608⟩,
  ⟨⟨⟨![4056, 4888, 5424, 6304, 8128], 8⟩, [⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 6, 7, 2], ![0, 5, 6, 1, 2]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 44340⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨77202, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 42726⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨15, by decide⟩],
    14134775254479525966440217190456152266951367705455274073139825242389086208⟩,
  ⟨⟨⟨![3344, 3368, 4064, 4724, 6100], 6⟩, [⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 786, 1022], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨17, by decide⟩],
    14134775254479525966440217190456152266951367705455274091568554917589155840⟩,
  ⟨⟨⟨![4261, 4575, 6108, 7388, 10068], 9⟩, [⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![456, 456, 676, 888, 1124], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![511, 511, 676, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨133476, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩], ⟨99000, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨130332, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨95856, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨23, by decide⟩],
    14134775254479525966440217190456108710810997973761218192856608147119276032⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0189_fast : w150D5Packet0189.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0189_checked : w150D5Packet0189.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0189_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0189_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0189) 96745881600000000 704921184 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0190 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5167, 5469, 7668, 8948, 12348], 11⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![456, 456, 676, 888, 1124], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![456, 456, 676, 884, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩, ⟨![456, 456, 774, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 10, 7, 8, 9]], [
      ⟨⟨![⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 130332⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 133476⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 133476⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 45624⟩⟩, [0, 1, 2], [6]⟩,
      ⟨⟨![⟨0, 2585⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨0, 2695⟩], ⟨0, 6540324⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 131904⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 2585⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨0, 2805⟩], ⟨0, 6626784⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2, 3], [1, 2, 2, 2, 3], [2, 2, 2, 3], [4, 4, 5], [6, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨1, by decide⟩],
    14134775254479525966440217190456108710810997973761369308584057776742858752⟩,
  ⟨⟨⟨![3710, 3834, 5532, 6412, 9312], 8⟩, [⟨![456, 456, 774, 786, 1128], 1⟩, ⟨![456, 456, 702, 786, 1200], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![456, 456, 676, 812, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩, ⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![456, 456, 676, 884, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨13, 0⟩, ⟨49, 0⟩], ⟨93264, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨49, 0⟩], ⟨93264, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨64968, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨5, by decide⟩],
    14134775254479525966440217190456086932739515033699707652609182143577325568⟩,
  ⟨⟨⟨![2293, 2319, 3406, 3956, 6026], 5⟩, [⟨![456, 456, 676, 786, 1226], 1⟩, ⟨![456, 456, 702, 786, 1200], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![456, 456, 676, 812, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨6, by decide⟩],
    14134775254479525966440217190456076043703773563668876824621744326994558976⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0190_fast : w150D5Packet0190.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0190_checked : w150D5Packet0190.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0190_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0190_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0190) 96745881600000000 1706422464 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0191 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7931, 9201, 11492, 14456, 14520], 16⟩, [⟨![456, 558, 786, 900, 900], 1⟩, ⟨![456, 660, 676, 904, 904], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![558, 558, 676, 904, 904], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![550, 550, 676, 912, 912], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![495, 495, 786, 912, 912], 1⟩, ⟨![456, 644, 676, 912, 912], 1⟩, ⟨![456, 656, 676, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩, ⟨![456, 534, 786, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 9, 10], ![0, 7, 8, 11, 10], ![0, 12, 1, 5, 4], ![0, 12, 1, 6, 4], ![0, 12, 8, 6, 4], ![0, 12, 8, 9, 4], ![0, 12, 9, 5, 4], ![0, 12, 9, 13, 5], ![0, 12, 9, 14, 10], ![0, 12, 9, 13, 14], ![0, 12, 15, 14, 10], ![0, 12, 15, 11, 10], ![0, 12, 8, 9, 10], ![0, 12, 8, 11, 10]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 102⟩], ⟨0, 185424⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨44784, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 95856⟩⟩, [0, 1, 2, 3], [4, 5, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47928⟩⟩, [0, 1, 2, 3], [6, 7, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34476⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45696⟩⟩, [3, 4, 5, 6, 7], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 165⟩, ⟨0, 153⟩, ⟨0, 220⟩], ⟨0, 485568⟩⟩, [4, 8, 9, 10], [5, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 143784⟩⟩, [4, 5, 8, 9, 10, 11, 12, 13], [6, 7, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨54216, 0⟩⟩, [6, 14, 15, 18], [7, 16, 17, 19]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨185424, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2365⟩, ⟨0, 2805⟩, ⟨0, 2193⟩, ⟨0, 0⟩], ⟨0, 4367328⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨165, 0⟩, ⟨0, 153⟩, ⟨0, 2585⟩], ⟨0, 2429928⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 858⟩, ⟨0, 825⟩, ⟨0, 765⟩, ⟨0, 1100⟩], ⟨0, 2442888⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 275⟩], ⟨0, 286128⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨45, 0⟩, ⟨51, 0⟩, ⟨145, 0⟩], ⟨221688, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨55824, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨1045, 0⟩, ⟨825, 0⟩, ⟨747, 0⟩, ⟨935, 0⟩], ⟨2365512, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [7, 8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [9, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [10, 11, 11, 7, 7, 8, 8, 8, 8, 8, 8], [11, 11, 7, 7, 8, 8, 8, 8, 8, 8], [7, 12, 12, 8, 8, 8, 8, 8, 8], [12, 12, 8, 8, 8, 8, 8, 8], [13, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8], [14, 9, 9, 15, 15], [9, 9, 15, 15], [16, 17, 17], [17, 17], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨26, by decide⟩],
    14134775254479525966440205498443314956588413505145800443775747675238957056⟩,
  ⟨⟨⟨![4068, 4876, 5424, 7208, 7224], 8⟩, [⟨![562, 562, 676, 900, 900], 1⟩, ⟨![456, 660, 676, 904, 904], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![558, 558, 676, 904, 904], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 45900⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 102⟩], ⟨0, 126276⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨1, by decide⟩],
    14134775254479525966440205498443314956585817356716533029961482427074347008⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0191_fast : w150D5Packet0191.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0191_checked : w150D5Packet0191.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0191_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0191_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0191) 96745881600000000 330690048 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0192 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7666, 8406, 11660, 14496, 15372], 16⟩, [⟨![456, 456, 786, 900, 1002], 1⟩, ⟨![456, 456, 774, 900, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 456, 762, 912, 1014], 1⟩, ⟨![456, 644, 676, 912, 912], 1⟩, ⟨![550, 550, 676, 912, 912], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![456, 656, 676, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![456, 534, 786, 912, 912], 1⟩, ⟨![495, 495, 786, 912, 912], 1⟩, ⟨![456, 456, 786, 912, 990], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 4, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 4, 5], ![0, 7, 8, 2, 5], ![0, 7, 8, 9, 2], ![0, 7, 9, 2, 3], ![0, 7, 9, 10, 3], ![0, 7, 9, 11, 12], ![0, 7, 9, 10, 11], ![0, 7, 13, 11, 12], ![0, 7, 13, 14, 12], ![0, 7, 8, 9, 12], ![0, 7, 8, 14, 12], ![0, 15, 6, 4, 5], ![0, 15, 7, 4, 5], ![0, 15, 7, 8, 5], ![0, 15, 7, 8, 14], ![0, 15, 7, 13, 14]], [
      ⟨⟨![⟨6, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨43, 0⟩], ⟨38700, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨43, 0⟩], ⟨33228, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨138174, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2598, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3498, 0⟩⟩, [0, 1, 2], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨660, 0⟩, ⟨0, 0⟩, ⟨294, 0⟩, ⟨2695, 0⟩], ⟨2957544, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨7975, 0⟩, ⟨2365, 0⟩, ⟨4606, 0⟩, ⟨5170, 0⟩], ⟨12988356, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨98, 0⟩, ⟨0, 825⟩], ⟨0, 565152⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨20, 0⟩, ⟨11, 0⟩], ⟨35652, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨54216, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10, 13], [11, 12, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 42300⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨550, 0⟩, ⟨490, 0⟩, ⟨0, 4125⟩], ⟨0, 3081576⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 275⟩], ⟨0, 286128⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨42300, 0⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨8304, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨10128, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 94⟩, ⟨0, 0⟩], ⟨0, 73884⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨83958, 0⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1698, 0⟩⟩, [15], [18, 19]⟩,
      ⟨⟨![⟨7975, 0⟩, ⟨2365, 0⟩, ⟨4042, 0⟩, ⟨0, 0⟩], ⟨7892052, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨94, 0⟩, ⟨0, 0⟩], ⟨124044, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨94, 0⟩, ⟨0, 0⟩], ⟨73884, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9], [6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9], [7, 10, 10, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9], [10, 10, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9], [11, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9], [12, 9, 9, 13, 13, 14, 14, 14, 14, 14], [9, 9, 13, 13, 14, 14, 14, 14, 14], [15, 16, 16, 14, 14, 14, 14, 14], [16, 16, 14, 14, 14, 14, 14], [9, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14], [17, 17, 18, 18], [19, 20, 20], [20, 20], [21], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨3, by decide⟩],
    14134775254479525966440205498443140732016549984652507195976742609914691584⟩,
  ⟨⟨⟨![3740, 3924, 5592, 7248, 8296], 8⟩, [⟨![456, 456, 676, 900, 1112], 1⟩, ⟨![456, 456, 676, 912, 1100], 1⟩, ⟨![456, 456, 762, 912, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 456, 774, 900, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 43⟩], ⟨0, 29172⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 33228⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 38700⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨7, by decide⟩],
    14134775254479525966440205498443053619730618224405860572077240077252558848⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0192_fast : w150D5Packet0192.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0192_checked : w150D5Packet0192.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0192_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0192_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0192) 96745881600000000 3866480640 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0193 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5192, 5544, 7962, 10251, 10651], 11⟩, [⟨![456, 456, 676, 1006, 1006], 1⟩, ⟨![456, 456, 676, 998, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 456, 762, 912, 1014], 1⟩, ⟨![456, 456, 786, 951, 951], 1⟩, ⟨![456, 534, 786, 912, 912], 1⟩, ⟨![495, 495, 786, 912, 912], 1⟩, ⟨![456, 456, 786, 912, 990], 1⟩, ⟨![456, 644, 676, 912, 912], 1⟩, ⟨![550, 550, 676, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 8], ![0, 9, 2, 3, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 8, 4], ![0, 9, 10, 7, 8], ![0, 9, 6, 7, 8]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨59, 0⟩, ⟨55, 0⟩], ⟨145374, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨117894, 0⟩⟩, [0], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 55⟩], ⟨0, 87102⟩⟩, [1], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨145, 0⟩, ⟨43, 0⟩, ⟨94, 0⟩, ⟨86, 0⟩], ⟨235788, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨106, 0⟩, ⟨110, 0⟩], ⟨232476, 0⟩⟩, [2, 3], [5, 6]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨94, 0⟩, ⟨86, 0⟩], ⟨189276, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨94, 0⟩, ⟨110, 0⟩], ⟨174204, 0⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨94, 0⟩, ⟨110, 0⟩], ⟨224364, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2], [3, 3, 3, 4], [5, 4, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨14, by decide⟩],
    14134775254479525966440199652436591408404877169913176330844663986184519680⟩,
  ⟨⟨⟨![2323, 2409, 3466, 4646, 5156], 5⟩, [⟨![456, 456, 676, 912, 1100], 1⟩, ⟨![456, 456, 676, 998, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 456, 762, 912, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨15, by decide⟩],
    14134775254479525966440199652436504296118945409666529706945161453522386944⟩,
  ⟨⟨⟨![6387, 7305, 10634, 11024, 11450], 13⟩, [⟨![456, 456, 896, 896, 896], 1⟩, ⟨![456, 660, 828, 828, 828], 1⟩, ⟨![456, 660, 786, 849, 849], 1⟩, ⟨![558, 558, 786, 849, 849], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![558, 558, 828, 828, 828], 1⟩, ⟨![558, 558, 792, 792, 900], 1⟩, ⟨![456, 660, 792, 792, 900], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![456, 558, 786, 900, 900], 1⟩, ⟨![456, 456, 888, 900, 900], 1⟩, ⟨![456, 456, 894, 894, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 4, 7], ![0, 1, 8, 5, 4], ![0, 1, 8, 4, 7], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 2, 5], ![0, 11, 8, 5, 4], ![0, 11, 8, 4, 7], ![0, 11, 9, 5, 4], ![0, 11, 9, 10, 5], ![0, 11, 12, 8, 7]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨17, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨70776, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 21⟩], ⟨0, 7200⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 141552⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 138816⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 70⟩, ⟨0, 34⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 138816⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨912, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 275⟩, ⟨0, 165⟩, ⟨0, 212⟩, ⟨0, 220⟩], ⟨0, 587712⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 191712⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩, ⟨0, 55⟩], ⟨0, 146928⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 26⟩, ⟨0, 17⟩, ⟨0, 34⟩], ⟨0, 68952⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨8112, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 17⟩, ⟨0, 34⟩], ⟨0, 69408⟩⟩, [9, 10], [13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7200, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 36⟩, ⟨0, 72⟩], ⟨0, 146928⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 4, 4, 4, 4, 4], [7, 8, 9, 9, 9, 9, 9], [8, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9], [10, 11, 11, 12], [11, 11, 12], [13, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨11, by decide⟩],
    14134775254479525181802500267121666573481808264749226342560442296184078336⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0193_fast : w150D5Packet0193.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0193_checked : w150D5Packet0193.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0193_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0193_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0193) 96745881600000000 14820161280 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0194 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6291, 7377, 9528, 9678, 10326], 12⟩, [⟨![621, 621, 786, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![456, 660, 792, 792, 900], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![456, 660, 828, 828, 828], 1⟩, ⟨![456, 660, 786, 849, 849], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![558, 558, 792, 792, 900], 1⟩, ⟨![558, 558, 828, 828, 828], 1⟩, ⟨![558, 558, 786, 849, 849], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 3, 8, 9], ![0, 7, 3, 4, 8], ![0, 7, 2, 3, 4], ![0, 5, 10, 8, 9], ![0, 5, 10, 11, 8], ![0, 5, 6, 11, 8], ![0, 5, 6, 4, 8], ![0, 5, 3, 8, 9], ![0, 5, 3, 4, 8]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨35496, 0⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 51⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 60180⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 42228⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨21, 0⟩], ⟨7200, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 26724⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26724⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 26724⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 160⟩, ⟨92, 0⟩, ⟨0, 357⟩, ⟨0, 357⟩], ⟨0, 603432⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨13, 0⟩, ⟨0, 42⟩, ⟨0, 84⟩], ⟨0, 108972⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 21⟩], ⟨0, 7200⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨55, 0⟩, ⟨0, 357⟩, ⟨357, 0⟩], ⟨42228, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3, 6, 6, 7, 7], [6, 6, 7, 7], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨9, by decide⟩],
    14134775254479525181802500267121666573479212116319958928746177048019468288⟩,
  ⟨⟨⟨![6336, 7152, 10542, 11010, 11760], 13⟩, [⟨![456, 456, 894, 894, 900], 1⟩, ⟨![456, 456, 888, 900, 900], 1⟩, ⟨![456, 456, 888, 888, 912], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![456, 558, 786, 900, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![456, 660, 792, 792, 900], 1⟩, ⟨![558, 558, 792, 792, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 5, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 3], ![0, 9, 5, 6, 4], ![0, 9, 5, 3, 4], ![0, 9, 7, 3, 4], ![0, 9, 7, 8, 3], ![0, 9, 8, 5, 3], ![0, 9, 8, 10, 5], ![0, 11, 8, 10, 12], ![0, 11, 9, 8, 10], ![0, 11, 9, 7, 8]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47724, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨912, 0⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨31614, 0⟩⟩, [0, 1, 2], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨35, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨62316, 0⟩⟩, [0, 1, 2], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨912, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩], ⟨23406, 0⟩⟩, [3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨46812, 0⟩⟩, [3, 4], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 99⟩, ⟨0, 135⟩, ⟨0, 119⟩, ⟨0, 153⟩], ⟨0, 349872⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 135⟩, ⟨0, 119⟩, ⟨0, 153⟩], ⟨0, 366288⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨27, 0⟩, ⟨9, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨31614, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨23406, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨162, 0⟩, ⟨144, 0⟩, ⟨136, 0⟩, ⟨153, 0⟩], ⟨397902, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨180, 0⟩, ⟨162, 0⟩, ⟨170, 0⟩, ⟨153, 0⟩], ⟨444714, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 46812⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46812⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [5, 6, 6, 6, 6, 6, 6, 7, 7, 7], [6, 6, 6, 6, 6, 6, 7, 7, 7], [8, 9, 9, 10, 10, 11, 11, 11], [9, 9, 10, 10, 11, 11, 11], [10, 12, 12, 11, 11, 11], [12, 12, 11, 11, 11], [13, 11, 11, 11], [11, 11, 11], [14, 14], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0143 w150MassD5Chunk0143_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨8, by decide⟩],
    14134775254479525181802500267121318124338081223762639846962432165535547392⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0194_fast : w150D5Packet0194.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0194_checked : w150D5Packet0194.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0194_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0194_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0194) 96745881600000000 4801687776 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0195 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4251, 4545, 7368, 8064, 8172], 9⟩, [⟨![456, 456, 876, 900, 912], 1⟩, ⟨![456, 456, 888, 900, 900], 1⟩, ⟨![456, 456, 888, 888, 912], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![456, 558, 786, 900, 900], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17124, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 28572⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨15300, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 30396⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨14, by decide⟩],
    14134775254479525181802500267121318124338081233666160161245474364694986752⟩,
  ⟨⟨⟨![4074, 4878, 6300, 6324, 7224], 8⟩, [⟨![564, 564, 786, 786, 900], 1⟩, ⟨![456, 660, 792, 792, 900], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![558, 558, 792, 792, 900], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 2], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 26724⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26724⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0144 w150MassD5Chunk0144_checked ⟨18, by decide⟩],
    14134775254479525181802500267121318124335485075333372433148166917370937344⟩,
  ⟨⟨⟨![3396, 3804, 5604, 5808, 6588], 7⟩, [⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 456, 888, 888, 912], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 1, 5, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨912, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3600, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨2, by decide⟩],
    14134775254479525181802500267121143899766217703269346599163427100211281920⟩,
  ⟨⟨⟨![4707, 5001, 8052, 8724, 9516], 10⟩, [⟨![456, 456, 786, 900, 1002], 1⟩, ⟨![456, 456, 888, 888, 912], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 456, 786, 888, 1014], 1⟩, ⟨![456, 456, 876, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 1, 2, 5], ![0, 7, 1, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 18696⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 34200⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨18696, 0⟩⟩, [0, 1], [3, 4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨32376, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17124, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨15300, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [3, 3, 3], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨8, by decide⟩],
    14134775254479525181802500267121143899766217713172866913446469299370721280⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0195_fast : w150D5Packet0195.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0195_checked : w150D5Packet0195.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0195_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0195_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0195) 96745881600000000 8413103232 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0196 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2331, 2433, 4083, 4185, 4968], 5⟩, [⟨![456, 456, 837, 837, 1014], 1⟩, ⟨![456, 456, 888, 888, 912], 1⟩, ⟨![456, 456, 786, 888, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨9, by decide⟩],
    14134775254479525181802500267121143899766217713173018029173918928994304000⟩,
  ⟨⟨⟨![2331, 2433, 3981, 4083, 5172], 5⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![456, 456, 786, 888, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 456, 837, 837, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨10, by decide⟩],
    14134775254479525181802500267121056787480285952926371405274416396332171264⟩,
  ⟨⟨⟨![4239, 4509, 7344, 8136, 8172], 9⟩, [⟨![456, 456, 888, 900, 900], 1⟩, ⟨![456, 456, 864, 912, 912], 1⟩, ⟨![456, 456, 876, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩, ⟨![495, 495, 786, 912, 912], 1⟩, ⟨![456, 534, 786, 912, 912], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![456, 558, 786, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨55824, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨44124, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨54000, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨42300, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨16, by decide⟩],
    14134775254479525181802488575108219477114735604187498430981317117234642944⟩,
  ⟨⟨⟨![3732, 3900, 6456, 7248, 7464], 8⟩, [⟨![456, 456, 786, 900, 1002], 1⟩, ⟨![456, 456, 864, 912, 912], 1⟩, ⟨![456, 456, 876, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩, ⟨![495, 495, 786, 912, 912], 1⟩, ⟨![456, 534, 786, 912, 912], 1⟩, ⟨![456, 456, 786, 912, 990], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨10128, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨8304, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨8304, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨20, by decide⟩],
    14134775254479525181802488575108045252542872083694205183182312051910377472⟩,
  ⟨⟨⟨![2319, 2397, 4008, 4599, 4677], 5⟩, [⟨![456, 456, 786, 951, 951], 1⟩, ⟨![456, 456, 864, 912, 912], 1⟩, ⟨![495, 495, 786, 912, 912], 1⟩, ⟨![456, 456, 786, 912, 990], 1⟩, ⟨![456, 534, 786, 912, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨21, by decide⟩],
    14134775254479525181802482729101495928931199268954874318050233428180205568⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0196_fast : w150D5Packet0196.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0196_checked : w150D5Packet0196.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0196_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0196_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0196) 96745881600000000 1948377888 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0197 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4992, 5304, 5328, 5352, 7824], 8⟩, [⟨![660, 660, 660, 660, 960], 1⟩, ⟨![606, 660, 660, 660, 1014], 1⟩, ⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![660, 672, 672, 672, 924], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨11, 0⟩], ⟨11220, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨11, 0⟩], ⟨1320, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩], ⟨1320, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨25, by decide⟩],
    14134775043854947337152309022814137949865341036459285900551577554940592128⟩,
  ⟨⟨⟨![4296, 5304, 5328, 5352, 8520], 8⟩, [⟨![606, 660, 660, 660, 1014], 1⟩, ⟨![504, 660, 660, 660, 1116], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨16392, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨5172, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩], ⟨5172, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨29, by decide⟩],
    14134775043854947337152309022814050837579409276212639276652075022278459392⟩,
  ⟨⟨⟨![3840, 5304, 5328, 5352, 8976], 8⟩, [⟨![504, 660, 660, 660, 1116], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![492, 660, 660, 660, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨33, by decide⟩],
    14134775043854947337152309022814007281436443396089315964125863003643969536⟩,
  ⟨⟨⟨![2376, 3312, 3324, 3336, 5652], 5⟩, [⟨![492, 660, 660, 660, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨34, by decide⟩],
    14134775043854947337152309022813985503364960456027654308150987370478436352⟩,
  ⟨⟨⟨![2352, 3312, 3324, 3348, 5664], 5⟩, [⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨35, by decide⟩],
    14134775043854947337152309022813985503364960465931174622434029569637875712⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0197_fast : w150D5Packet0197.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0197_checked : w150D5Packet0197.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0197_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0197_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0197) 96745881600000000 31850496 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0198 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2328, 3312, 3336, 3348, 5676], 5⟩, [⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨36, by decide⟩],
    14134775043854947337152309022813985503364960465931325738161479199261458432⟩,
  ⟨⟨⟨![2772, 3972, 3984, 4008, 6864], 6⟩, [⟨![456, 660, 660, 660, 1164], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨38, by decide⟩],
    14134775043854947337152309022813985503364960465931326328456726608013688832⟩,
  ⟨⟨⟨![7440, 7968, 8016, 8088, 11688], 12⟩, [⟨![660, 672, 672, 672, 924], 1⟩, ⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![660, 660, 660, 676, 944], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 7, 3, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 5, 3], ![0, 10, 11, 7, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨35592, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 4728⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨41, 0⟩, ⟨141, 0⟩], ⟨130296, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨3960, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩], ⟨30216, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨2, 0⟩], ⟨0, 4728⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨123, 0⟩], ⟨114168, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨35, 0⟩], ⟨24840, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 0, 0], [0, 0], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨6, by decide⟩],
    14134775043854947337152215486709348772078576000629992058438319575257841664⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0198_fast : w150D5Packet0198.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0198_checked : w150D5Packet0198.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0198_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0198_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0198) 96745881600000000 15261696 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0199 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6348, 7968, 8016, 8088, 12780], 12⟩, [⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 7, 3, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 5, 3], ![0, 10, 11, 7, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39444, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 6252⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨53, 0⟩], ⟨50868, 0⟩⟩, [3, 8], [4, 5, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 6252⟩⟩, [6, 7], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [4, 0, 0], [0, 0], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨18, by decide⟩],
    14134775043854947337152215486709261659792644240383345434538817042595708928⟩,
  ⟨⟨⟨![5676, 7968, 8016, 8088, 13452], 12⟩, [⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 6], ![0, 1, 3, 4, 5], ![0, 7, 1, 5, 6], ![0, 7, 8, 1, 6], ![0, 7, 8, 9, 6], ![0, 10, 3, 5, 6], ![0, 10, 3, 4, 5], ![0, 10, 7, 5, 6], ![0, 10, 7, 9, 6], ![0, 10, 11, 4, 5], ![0, 10, 11, 7, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3156, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 3828⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨12828, 0⟩⟩, [3, 8], [4, 5, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨7452, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [6, 8, 9], [7, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [6, 7], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 1, 1, 8, 8], [1, 1, 8, 8], [4, 7, 7], [7, 7], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨30, by decide⟩],
    14134775043854947337152215486709218103649678360260022122012605023961219072⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0199_fast : w150D5Packet0199.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0199_checked : w150D5Packet0199.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0199_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0199_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0199) 96745881600000000 18579456 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0200 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4660, 6642, 6682, 6748, 11268], 10⟩, [⟨![456, 670, 670, 676, 1128], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 7, 3, 4, 5], ![0, 7, 3, 5, 6], ![0, 7, 8, 3, 6], ![0, 9, 8, 3, 6], ![0, 9, 1, 2, 3], ![0, 9, 1, 3, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨4512, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 7⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 10320⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 5388⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨4020, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4932, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2484, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2], [1, 1, 1, 2, 2, 2], [3, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨39, by decide⟩],
    14134775043854947337152215486709218103649678370163542436295647223120658432⟩,
  ⟨⟨⟨![4644, 6638, 6666, 6744, 11308], 10⟩, [⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![456, 670, 670, 676, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![456, 668, 668, 676, 1132], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 2, 6, 5], ![0, 1, 7, 6, 5], ![0, 8, 3, 9, 5], ![0, 8, 3, 4, 5], ![0, 8, 2, 4, 5], ![0, 8, 2, 6, 5], ![0, 8, 2, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨4512, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 3144⟩⟩, [0], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨20, 0⟩], ⟨18480, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨20, 0⟩], ⟨18480, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 3828⟩⟩, [1, 2, 3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨4488, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨3828, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3144, 0⟩⟩, [4, 5], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨8, 0⟩], ⟨6996, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 684⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1], [2, 3, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [5, 6, 6, 7], [6, 6, 7], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨48, by decide⟩],
    14134775043854947337152215486709196325578195430101880780320771589955125248⟩,
  ⟨⟨⟨![4600, 6628, 6688, 6744, 11340], 10⟩, [⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 668, 668, 676, 1132], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 1, 7, 2, 3], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 2, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 3372⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨9, 0⟩], ⟨10776, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨9, 0⟩], ⟨9456, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4488, 0⟩⟩, [4, 5], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨9, 0⟩], ⟨8796, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2484⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3], [4, 4, 4, 4, 4], [5, 6, 6, 7], [6, 6, 7], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨57, by decide⟩],
    14134775043854947337152215486709196325578195430102031896048221219578707968⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0200_fast : w150D5Packet0200.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0200_checked : w150D5Packet0200.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0200_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0200_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0200) 96745881600000000 1591296 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0201 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3668, 5300, 5320, 5392, 9120], 8⟩, [⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![456, 668, 668, 676, 1132], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨61, by decide⟩],
    14134775043854947337152215486709196325578195430102032486343468628330938368⟩,
  ⟨⟨⟨![5706, 5976, 6012, 6840, 7866], 9⟩, [⟨![660, 660, 660, 786, 834], 1⟩, ⟨![660, 660, 660, 720, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨2, 0⟩], ⟨2892, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨67, by decide⟩],
    14134775043854947337152168718657476856900784044195149009339475310466301952⟩,
  ⟨⟨⟨![4968, 5304, 5328, 5976, 7224], 8⟩, [⟨![660, 660, 660, 720, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 23880⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 23880⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨33780, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨71, by decide⟩],
    14134775043854947337152168718657128407757057003208562513741465179817771008⟩,
  ⟨⟨⟨![4944, 5304, 5352, 5952, 7248], 8⟩, [⟨![660, 660, 672, 696, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨28848, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨2484, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨7416, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨75, by decide⟩],
    14134775043854947337152168718657128407757057003208638071605186696094679040⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0201_fast : w150D5Packet0201.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0201_checked : w150D5Packet0201.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0201_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0201_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0201) 96745881600000000 153928704 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0202 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4920, 5328, 5352, 5928, 7272], 8⟩, [⟨![660, 672, 672, 684, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨32904, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 7416⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨79, by decide⟩],
    14134775043854947337152168718657128407757057003208638366751965975540662272⟩,
  ⟨⟨⟨![6768, 7968, 8016, 8892, 11556], 12⟩, [⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 3, 4], ![0, 7, 10, 9, 4], ![0, 8, 6, 5, 4], ![0, 8, 11, 6, 4], ![0, 8, 11, 9, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 5376⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 16596⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8], [2, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨858, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1902⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [3, 4, 5, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨5376, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 26958⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 281⟩, ⟨8, 0⟩, ⟨8, 0⟩], ⟨0, 189024⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [0, 4, 4, 5, 5, 1, 1, 1], [4, 4, 5, 5, 1, 1, 1], [5, 6, 6, 1, 1, 1], [6, 6, 1, 1, 1], [7, 1, 1, 1], [1, 1, 1], [8, 8], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨4, by decide⟩],
    14134775043854947337152168718656954183185193482715345118952960910216396800⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0202_fast : w150D5Packet0202.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0202_checked : w150D5Packet0202.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0202_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0202_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0202) 96745881600000000 395642880 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0203 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7368, 7968, 8016, 8232, 11616], 12⟩, [⟨![660, 660, 660, 676, 944], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 3, 4], ![0, 7, 10, 9, 4], ![0, 11, 6, 5, 4], ![0, 11, 8, 5, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12540⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 112356⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 37116⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [3, 4, 5, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 39036⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨8016, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 41076⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [0, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [5, 7, 7, 6, 6, 6], [7, 7, 6, 6, 6], [8, 6, 6, 6], [6, 6, 6], [2, 2], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨16, by decide⟩],
    14134775043854947337152168718656954183185193482715345137381690585416466432⟩,
  ⟨⟨⟨![4482, 5976, 6012, 6534, 9396], 9⟩, [⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 7164⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨12336, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨22, by decide⟩],
    14134775043854947337152168718656867070899261722468698495053458377554264064⟩,
  ⟨⟨⟨![4632, 6624, 6672, 7422, 10650], 10⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 2, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨13, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨9072, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 31512⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨19632, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨8412, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨30, by decide⟩],
    14134775043854947337152168718656867070899261732372218809336500576713703424⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0203_fast : w150D5Packet0203.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0203_checked : w150D5Packet0203.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0203_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0203_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0203) 96745881600000000 288064512 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0204 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7188, 9288, 9348, 9600, 14976], 14⟩, [⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 2, 7, 3, 4], ![0, 2, 7, 8, 4], ![0, 9, 5, 2, 4], ![0, 9, 5, 6, 4], ![0, 9, 2, 8, 4], ![0, 9, 10, 2, 8], ![0, 9, 10, 11, 8], ![0, 9, 12, 6, 4], ![0, 9, 12, 8, 4], ![0, 9, 12, 11, 8], ![0, 13, 2, 7, 8], ![0, 13, 10, 2, 8], ![0, 13, 10, 11, 8]], [
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨16392, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 71⟩, ⟨0, 71⟩, ⟨0, 55⟩], ⟨0, 140340⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [0, 1, 2], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 143172⟩⟩, [0, 1, 2], [13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 59⟩, ⟨51, 0⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [3, 5, 6], [4, 7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨61, 0⟩, ⟨0, 0⟩], ⟨47760, 0⟩⟩, [3, 4], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [3, 4, 7, 11], [8, 9, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 55⟩, ⟨47, 0⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [5, 6], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [5, 6], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 16392⟩⟩, [5, 6, 7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 49⟩, ⟨61, 0⟩, ⟨0, 0⟩], ⟨11460, 0⟩⟩, [7], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 11256⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 61⟩], ⟨0, 60336⟩⟩, [10], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [13], [14, 15]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7], [6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7], [4, 5, 8, 8, 9, 9, 9, 10, 10, 10], [5, 8, 8, 9, 9, 9, 10, 10, 10], [7, 7, 11, 11, 11, 10, 10, 10], [12, 13, 13, 13, 10, 10, 10], [13, 13, 13, 10, 10, 10], [14, 15, 10, 10, 10], [7, 10, 10, 10], [10, 10, 10], [16, 16], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨6, by decide⟩],
    14134775043854947337152168718656867070899261722468698513482188052754333696⟩,
  ⟨⟨⟨![3264, 4632, 4668, 4860, 7776], 7⟩, [⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2484, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨9, by decide⟩],
    14134775043854947337152168718656867070899261732372218827765230251913773056⟩,
  ⟨⟨⟨![4236, 5976, 6012, 6108, 10068], 9⟩, [⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 1, 5, 4], ![0, 7, 1, 6, 5], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨6744, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨5424, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨15, by decide⟩],
    14134775043854947337152168718656823514756295842345375200955976034119843840⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0204_fast : w150D5Packet0204.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0204_checked : w150D5Packet0204.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0204_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0204_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0204) 96745881600000000 85929984 = true := by decide +kernel

end Goldbach.DS7.Finite

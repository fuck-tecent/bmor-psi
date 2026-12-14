import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data013
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data014

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data027 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0087 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5668, 5962, 6550, 11556, 13464], 12⟩, [⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 456, 648, 912, 1128], 1⟩, ⟨![456, 552, 552, 912, 1128], 1⟩, ⟨![520, 520, 520, 912, 1128], 1⟩, ⟨![486, 486, 486, 1014, 1128], 1⟩, ⟨![456, 501, 501, 1014, 1128], 1⟩, ⟨![456, 456, 546, 1014, 1128], 1⟩, ⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![456, 507, 507, 1014, 1116], 1⟩, ⟨![490, 490, 490, 1014, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![524, 524, 524, 912, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 5, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨0, 3192⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 34⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨0, 9576⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨44052, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩], ⟨42024, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨39996, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨13332, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩], ⟨42024, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨11, by decide⟩],
    14134775254479536951368236579127797452607480937796596345098397208335613952⟩,
  ⟨⟨⟨![5612, 5822, 6242, 11556, 13968], 12⟩, [⟨![456, 456, 648, 912, 1128], 1⟩, ⟨![456, 456, 576, 912, 1200], 1⟩, ⟨![456, 516, 516, 912, 1200], 1⟩, ⟨![496, 496, 496, 912, 1200], 1⟩, ⟨![462, 462, 462, 1014, 1200], 1⟩, ⟨![456, 465, 465, 1014, 1200], 1⟩, ⟨![456, 456, 474, 1014, 1200], 1⟩, ⟨![456, 456, 546, 1014, 1128], 1⟩, ⟨![456, 501, 501, 1014, 1128], 1⟩, ⟨![486, 486, 486, 1014, 1128], 1⟩, ⟨![456, 552, 552, 912, 1128], 1⟩, ⟨![520, 520, 520, 912, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 5, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 6840⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 34⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨0, 20520⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨29, 0⟩], ⟨52968, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨11, 0⟩, ⟨5, 0⟩, ⟨8, 0⟩], ⟨19200, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨7944, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 32448⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨7944, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨8, 0⟩], ⟨19200, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 32448⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0060 w150MassD5Chunk0060_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨7, by decide⟩],
    14134775254479536951368236579127775674535997997734934689123521575170080768⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0087_fast : w150D5Packet0087.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0087_checked : w150D5Packet0087.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0087_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0087_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0087) 96745881600000000 5665572864 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0088 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3694, 3763, 3901, 7704, 9738], 8⟩, [⟨![456, 456, 456, 912, 1320], 1⟩, ⟨![456, 456, 456, 1014, 1218], 1⟩, ⟨![456, 456, 474, 1014, 1200], 1⟩, ⟨![456, 465, 465, 1014, 1200], 1⟩, ⟨![462, 462, 462, 1014, 1200], 1⟩, ⟨![456, 456, 576, 912, 1200], 1⟩, ⟨![456, 516, 516, 912, 1200], 1⟩, ⟨![496, 496, 496, 912, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 3⟩], ⟨20520, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨20520, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨6840, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨11, by decide⟩],
    14134775254479536951368236579127764785500256527704103861136083758587314176⟩,
  ⟨⟨⟨![2450, 2552, 2603, 5172, 5223], 5⟩, [⟨![524, 524, 524, 1014, 1014], 1⟩, ⟨![507, 507, 507, 1014, 1065], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 456, 1116, 1116], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨12, by decide⟩],
    14134775254479536951368233656124566346944610410550178353619339444182056960⟩,
  ⟨⟨⟨![2382, 2484, 2637, 5172, 5325], 5⟩, [⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![507, 507, 507, 1014, 1065], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 456, 1116, 1116], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨13, by decide⟩],
    14134775254479536951368233656124566346944610410550253911483060960458964992⟩,
  ⟨⟨⟨![2331, 2433, 2790, 5172, 5274], 5⟩, [⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 456, 1116, 1116], 1⟩, ⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨14, by decide⟩],
    14134775254479536951368233656124566346944610410550235022017147074064154624⟩,
  ⟨⟨⟨![2331, 2484, 2586, 5172, 5427], 5⟩, [⟨![456, 507, 507, 1014, 1116], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![456, 456, 456, 1116, 1116], 1⟩, ⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![507, 507, 507, 1014, 1065], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨15, by decide⟩],
    14134775254479536951368233656124566346944610410550254206629840239904948224⟩,
  ⟨⟨⟨![2365, 2416, 2518, 5172, 5529], 5⟩, [⟨![490, 490, 490, 1014, 1116], 1⟩, ⟨![456, 456, 456, 1116, 1116], 1⟩, ⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![456, 507, 507, 1014, 1116], 1⟩, ⟨![507, 507, 507, 1014, 1065], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨16, by decide⟩],
    14134775254479536951368233656124566346944610410550254225058569915105017856⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0088_fast : w150D5Packet0088.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0088_checked : w150D5Packet0088.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0088_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0088_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0088) 96745881600000000 3859830144 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0089 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3712, 3808, 4000, 8304, 8976], 8⟩, [⟨![456, 456, 456, 1116, 1116], 1⟩, ⟨![456, 456, 456, 1104, 1128], 1⟩, ⟨![456, 456, 546, 1014, 1128], 1⟩, ⟨![456, 501, 501, 1014, 1128], 1⟩, ⟨![486, 486, 486, 1014, 1128], 1⟩, ⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![456, 507, 507, 1014, 1116], 1⟩, ⟨![490, 490, 490, 1014, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨39996, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨39996, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨13332, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨0, by decide⟩],
    14134775254479536951368233656124522790801644530426930912532357896470528000⟩,
  ⟨⟨⟨![3684, 3738, 3846, 8220, 9312], 8⟩, [⟨![456, 456, 456, 1104, 1128], 1⟩, ⟨![456, 456, 456, 1032, 1200], 1⟩, ⟨![456, 456, 474, 1014, 1200], 1⟩, ⟨![456, 465, 465, 1014, 1200], 1⟩, ⟨![462, 462, 462, 1014, 1200], 1⟩, ⟨![456, 456, 546, 1014, 1128], 1⟩, ⟨![456, 501, 501, 1014, 1128], 1⟩, ⟨![486, 486, 486, 1014, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩], ⟨7944, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨7944, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨7944, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨4, by decide⟩],
    14134775254479536951368233656124501012730161590365269256557482263304994816⟩,
  ⟨⟨⟨![2286, 2295, 2313, 5088, 6018], 5⟩, [⟨![456, 456, 456, 1014, 1218], 1⟩, ⟨![456, 456, 456, 1032, 1200], 1⟩, ⟨![456, 456, 474, 1014, 1200], 1⟩, ⟨![456, 465, 465, 1014, 1200], 1⟩, ⟨![462, 462, 462, 1014, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨5, by decide⟩],
    14134775254479536951368233656124490123694420120334438428570044446722228224⟩,
  ⟨⟨⟨![5643, 5841, 5976, 6012, 8928], 9⟩, [⟨![660, 660, 660, 660, 960], 1⟩, ⟨![606, 660, 660, 660, 1014], 1⟩, ⟨![621, 621, 672, 672, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩, ⟨![633, 633, 660, 660, 1014], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 4, 5], ![0, 7, 8, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 11220⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨11, 0⟩], ⟨11220, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 11⟩, ⟨11, 0⟩], ⟨0, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩], ⟨2640, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨11, by decide⟩],
    14134775254479530674266682418650193317206205674249476701649800063562547200⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0089_fast : w150D5Packet0089.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0089_checked : w150D5Packet0089.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0089_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0089_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0089) 96745881600000000 478384704 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0090 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6867, 7569, 7968, 8016, 12780], 12⟩, [⟨![606, 660, 660, 660, 1014], 1⟩, ⟨![504, 660, 660, 660, 1116], 1⟩, ⟨![582, 582, 660, 660, 1116], 1⟩, ⟨![570, 570, 672, 672, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![621, 621, 672, 672, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩, ⟨![633, 633, 660, 660, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 3, 5, 4], ![0, 7, 3, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 9, 5, 4], ![0, 7, 9, 10, 4], ![0, 11, 2, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 10, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩], ⟨11220, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨16392, 0⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨22356, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨28, 0⟩, ⟨0, 19⟩], ⟨6048, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨94, 0⟩, ⟨26, 0⟩, ⟨247, 0⟩], ⟨257976, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩], ⟨5172, 0⟩⟩, [3, 4, 5, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 9⟩], ⟨0, 6048⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨56, 0⟩, ⟨0, 12⟩, ⟨0, 165⟩, ⟨56, 0⟩], ⟨0, 45924⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [9, 7, 7, 7], [7, 7, 7], [1, 1], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨23, by decide⟩],
    14134775254479530674266682418650106204920273914002830077750297530900414464⟩,
  ⟨⟨⟨![6354, 7398, 7968, 8016, 13464], 12⟩, [⟨![504, 660, 660, 660, 1116], 1⟩, ⟨![492, 660, 660, 660, 1128], 1⟩, ⟨![576, 576, 660, 660, 1128], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![570, 570, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩, ⟨![582, 582, 660, 660, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 3, 5, 4], ![0, 7, 3, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 9, 5, 4], ![0, 7, 9, 10, 4], ![0, 11, 2, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 10, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨11880, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3144, 0⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨32136, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨8736, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨48480, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [3, 4, 5, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 8736⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨26040, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [9, 7, 7, 7], [7, 7, 7], [1, 1], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨35, by decide⟩],
    14134775254479530674266682418650062648777308033879506765224085512265924608⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0090_fast : w150D5Packet0090.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0090_checked : w150D5Packet0090.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0090_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0090_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0090) 96745881600000000 290760192 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0091 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6084, 7020, 7968, 8016, 14112], 12⟩, [⟨![540, 540, 660, 660, 1200], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![558, 558, 660, 660, 1164], 1⟩, ⟨![558, 558, 672, 672, 1140], 1⟩, ⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![528, 528, 672, 672, 1200], 1⟩, ⟨![534, 534, 660, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 1, 3, 4], ![0, 10, 1, 6, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 6, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨2400, 0⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨5, 0⟩, ⟨28, 0⟩, ⟨3, 0⟩], ⟨27480, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨10980, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨11220, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨900, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨15, 0⟩], ⟨0, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨6, 0⟩], ⟨1200, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨12, 0⟩], ⟨20400, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨36000, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 0, 0], [0, 0], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨4, by decide⟩],
    14134775254479530674266682418650040870708421252150783953073966956048023552⟩,
  ⟨⟨⟨![4632, 6300, 6624, 6672, 11772], 10⟩, [⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![456, 660, 660, 660, 1164], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 2, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 7⟩, ⟨3, 0⟩], ⟨0, 3432⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3168⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨3, 0⟩], ⟨0, 2400⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨4, 0⟩, ⟨0, 1⟩], ⟨2724, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 900⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 576⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨12, by decide⟩],
    14134775254479530674266682418650040870708421252150784543369214364800253952⟩,
  ⟨⟨⟨![4200, 4920, 5304, 5328, 9048], 8⟩, [⟨![492, 660, 660, 660, 1128], 1⟩, ⟨![576, 576, 660, 660, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![570, 570, 660, 660, 1140], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 7, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 25200⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩], ⟨25200, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨16, by decide⟩],
    14134775254479530674266682418650040870705825093817845109249209879100391424⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0091_fast : w150D5Packet0091.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0091_checked : w150D5Packet0091.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0091_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0091_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0091) 96745881600000000 193840128 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0092 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4164, 4908, 5304, 5352, 9072], 8⟩, [⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![570, 570, 660, 660, 1140], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 7, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨28800, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨15, 0⟩], ⟨0, 1800⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨20, by decide⟩],
    14134775254479530674266682418650040870705825103721365423532252078259830784⟩,
  ⟨⟨⟨![6192, 7296, 7968, 8016, 13728], 12⟩, [⟨![558, 558, 660, 660, 1164], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![570, 570, 660, 660, 1140], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![558, 558, 672, 672, 1140], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 6], ![0, 1, 3, 4, 6], ![0, 7, 2, 3, 4], ![0, 8, 1, 2, 4], ![0, 8, 1, 4, 6], ![0, 8, 7, 9, 4], ![0, 8, 10, 4, 6], ![0, 8, 10, 9, 4], ![0, 8, 7, 2, 4], ![0, 7, 11, 3, 4], ![0, 7, 11, 9, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 32⟩, ⟨17, 0⟩], ⟨6840, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 27960⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2], [10, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨0, 6840⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨10104, 0⟩⟩, [3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 39180⟩⟩, [3], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨16, 0⟩], ⟨0, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 20088⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [4, 5, 10], [7, 8, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [4, 5, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩], ⟨1116, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1116, 0⟩⟩, [6], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨1116, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3], [5, 5, 5, 5, 5, 5, 6, 6], [7, 8, 9, 9, 10, 11, 11], [8, 9, 9, 10, 11, 11], [12, 12, 13, 11, 11], [10, 14, 11, 11], [14, 11, 11], [11, 11], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨32, by decide⟩],
    14134775254479530674266682418650040870705825103721516539259701707883413504⟩,
  ⟨⟨⟨![3264, 4584, 4632, 4668, 8052], 7⟩, [⟨![456, 660, 660, 660, 1164], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨35, by decide⟩],
    14134775254479530674266682418650040870705825103721517129554949116635643904⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0092_fast : w150D5Packet0092.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0092_checked : w150D5Packet0092.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0092_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0092_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0092) 96745881600000000 80372736 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0093 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4410, 4806, 5976, 6012, 11196], 9⟩, [⟨![540, 540, 660, 660, 1200], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![528, 528, 672, 672, 1200], 1⟩, ⟨![534, 534, 660, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 1, 5, 4], ![0, 7, 1, 6, 5], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨11, 0⟩], ⟨7920, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨7920, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨10, 0⟩, ⟨0, 12⟩], ⟨0, 2400⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨6, 0⟩], ⟨1200, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨41, by decide⟩],
    14134775254479530674266682418650029981672679782119953125086529139465256960⟩,
  ⟨⟨⟨![4632, 5388, 6624, 6672, 12684], 10⟩, [⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 6], ![0, 1, 3, 4, 6], ![0, 7, 8, 2, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 4, 6], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 5⟩, ⟨7, 0⟩], ⟨4680, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 12600⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 6⟩, ⟨4, 0⟩], ⟨0, 4680⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨1, 0⟩], ⟨15336, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9864⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨7416, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨7, by decide⟩],
    14134775254479530674266682418650029981672679782119953715381776548217487360⟩,
  ⟨⟨⟨![5064, 5124, 7287, 7341, 14784], 11⟩, [⟨![456, 456, 669, 669, 1350], 1⟩, ⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![456, 456, 666, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![459, 459, 660, 672, 1350], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![465, 465, 660, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 5, 4], ![0, 6, 7, 5, 4], ![0, 6, 7, 8, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 7, 5, 4], ![0, 9, 7, 8, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 8, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 5], [1, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 6720⟩⟩, [0, 1], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 3132⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2676⟩⟩, [2, 3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 3132⟩⟩, [3, 7], [4, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 3588⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 6720⟩⟩, [5, 6], [9, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2676⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨1, 0⟩], ⟨0, 4500⟩⟩, [9], [10]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 3, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [0, 6, 6, 7, 7], [6, 6, 7, 7], [5, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨18, by decide⟩],
    14134775254479530674266682418650029981672679782119953752266257496381849600⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0093_fast : w150D5Packet0093.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0093_checked : w150D5Packet0093.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0093_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0093_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0093) 96745881600000000 251950176 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0094 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3660, 3684, 5295, 5337, 10824], 8⟩, [⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 456, 666, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![459, 459, 660, 672, 1350], 1⟩, ⟨![456, 456, 669, 669, 1350], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![465, 465, 660, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨2484, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1824, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1824, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨22, by decide⟩],
    14134775254479530674266682418650024537154809047104538338272538588090466304⟩,
  ⟨⟨⟨![7476, 7772, 7992, 8088, 11872], 12⟩, [⟨![660, 660, 672, 672, 936], 1⟩, ⟨![621, 621, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![660, 660, 660, 676, 944], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 7], ![0, 1, 3, 4, 6], ![0, 1, 8, 2, 3], ![0, 1, 8, 3, 7], ![0, 9, 3, 6, 7], ![0, 9, 3, 4, 6], ![0, 9, 10, 6, 7], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 9, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 11⟩, ⟨0, 33⟩], ⟨0, 29568⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨11, 0⟩, ⟨0, 2⟩], ⟨6048, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩], ⟨31536, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨2, 0⟩], ⟨0, 3408⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 6⟩, ⟨0, 35⟩, ⟨0, 0⟩], ⟨0, 23520⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 41⟩], ⟨0, 28896⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 41⟩, ⟨0, 123⟩], ⟨0, 118128⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨41, 0⟩, ⟨123, 0⟩], ⟨118128, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 35⟩], ⟨0, 26160⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨35, 0⟩], ⟨26160, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [1, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 8, 9, 9, 9], [8, 9, 9, 9], [9, 9, 9], [10, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨34, by decide⟩],
    14134775254479530674266588882545404139419440638420182859536542083879796736⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0094_fast : w150D5Packet0094.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0094_checked : w150D5Packet0094.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0094_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0094_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0094) 96745881600000000 38556576 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0095 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9060, 10060, 10656, 10784, 17040], 16⟩, [⟨![621, 621, 672, 672, 1014], 1⟩, ⟨![570, 570, 672, 672, 1116], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 4], ![0, 1, 6, 7, 2], ![0, 1, 7, 8, 5], ![0, 1, 7, 2, 5], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 9, 10, 5, 3], ![0, 9, 10, 11, 3], ![0, 9, 11, 3, 4], ![0, 9, 11, 12, 4], ![0, 13, 6, 2, 4], ![0, 13, 6, 7, 2], ![0, 13, 14, 7, 2], ![0, 13, 14, 9, 2], ![0, 13, 9, 2, 4], ![0, 13, 9, 12, 4], ![0, 14, 7, 8, 5], ![0, 14, 7, 2, 5], ![0, 14, 15, 8, 5], ![0, 14, 15, 10, 5], ![0, 14, 9, 2, 5], ![0, 14, 9, 10, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 28896⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 46⟩], ⟨0, 31584⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 1, 2, 6, 7, 8, 9, 10, 11, 12], [3, 4, 5, 13, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39444, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 14, 18, 19, 20], [6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨47, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨54732, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 6252⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13], [14, 15, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨1, 0⟩], ⟨0, 8736⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨42, 0⟩], ⟨37632, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 92⟩, ⟨0, 159⟩], ⟨0, 176124⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨172, 0⟩, ⟨0, 32⟩, ⟨70, 0⟩, ⟨1855, 0⟩], ⟨1380540, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨53, 0⟩], ⟨50868, 0⟩⟩, [6, 7, 8, 16], [9, 10, 11, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 23724⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨23520, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨82, 0⟩, ⟨286, 0⟩, ⟨779, 0⟩, ⟨184, 0⟩], ⟨875664, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩, ⟨86, 0⟩], ⟨69012, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨56, 0⟩, ⟨0, 12⟩, ⟨0, 165⟩, ⟨22, 0⟩], ⟨0, 68772⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨11, 0⟩, ⟨33, 0⟩], ⟨29568, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨172, 0⟩, ⟨0, 32⟩, ⟨0, 491⟩, ⟨172, 0⟩], ⟨0, 127428⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 6, 6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2], [9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2], [10, 12, 12, 11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2], [12, 12, 11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2], [13, 11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2], [11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2], [2, 5, 5, 3, 3, 14, 14, 14, 14, 14, 14], [5, 5, 3, 3, 14, 14, 14, 14, 14, 14], [3, 15, 15, 14, 14, 14, 14, 14, 14], [15, 15, 14, 14, 14, 14, 14, 14], [10, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [16, 17, 17, 3, 3], [17, 17, 3, 3], [3, 18, 18], [18, 18], [19], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨9, by decide⟩],
    14134775254479530674266588882545317027133508878173536235637039551217664000⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0095_fast : w150D5Packet0095.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0095_checked : w150D5Packet0095.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0095_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0095_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0095) 96745881600000000 176256000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0096 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8388, 9836, 10656, 10784, 17936], 16⟩, [⟨![570, 570, 672, 672, 1116], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 4], ![0, 1, 6, 7, 2], ![0, 1, 7, 8, 5], ![0, 1, 7, 2, 5], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 9, 10, 5, 3], ![0, 9, 10, 11, 3], ![0, 9, 11, 3, 4], ![0, 9, 11, 12, 4], ![0, 13, 6, 2, 4], ![0, 13, 6, 7, 2], ![0, 13, 14, 7, 2], ![0, 13, 14, 9, 2], ![0, 13, 9, 2, 4], ![0, 13, 9, 12, 4], ![0, 14, 7, 8, 5], ![0, 14, 7, 2, 5], ![0, 14, 15, 8, 5], ![0, 14, 15, 10, 5], ![0, 14, 9, 2, 5], ![0, 14, 9, 10, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 10080⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩], ⟨0, 32928⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 1, 2, 6, 7, 8, 9, 10, 11, 12], [3, 4, 5, 13, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 14, 18, 19, 20], [6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨28320, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13], [14, 15, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩], ⟨40320, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 3⟩], ⟨0, 13908⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨41, 0⟩, ⟨43, 0⟩, ⟨129, 0⟩], ⟨164604, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨12828, 0⟩⟩, [6, 7, 8, 16], [9, 10, 11, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 29100⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨28896, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨75, 0⟩, ⟨115, 0⟩, ⟨72, 0⟩], ⟨207744, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩], ⟨41460, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨15960, 0⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨42, 0⟩], ⟨37632, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨41, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩], ⟨89340, 0⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2], [8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2], [9, 11, 11, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2], [11, 11, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2], [12, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2], [10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2], [2, 5, 5, 3, 3, 13, 13, 13, 13, 13, 13], [5, 5, 3, 3, 13, 13, 13, 13, 13, 13], [3, 14, 14, 13, 13, 13, 13, 13, 13], [14, 14, 13, 13, 13, 13, 13, 13], [9, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [15, 16, 16, 3, 3], [16, 16, 3, 3], [3, 17, 17], [17, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨33, by decide⟩],
    14134775254479530674266588882545273470990542998050212923110827532583174144⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0096_fast : w150D5Packet0096.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0096_checked : w150D5Packet0096.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0096_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0096_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0096) 96745881600000000 25012224 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0097 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6234, 7358, 7992, 8096, 13520], 12⟩, [⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 5, 7, 8, 9], ![0, 5, 7, 10, 9], ![0, 5, 8, 9, 6], ![0, 5, 8, 6, 4], ![0, 5, 3, 7, 8], ![0, 5, 3, 8, 4], ![0, 11, 5, 10, 9], ![0, 11, 5, 9, 6], ![0, 11, 1, 5, 6]], [
      ⟨⟨![⟨147, 0⟩, ⟨141, 0⟩, ⟨98, 0⟩, ⟨0, 0⟩], ⟨227712, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨4728, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 46⟩, ⟨0, 0⟩], ⟨0, 30912⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨147, 0⟩, ⟨141, 0⟩, ⟨98, 0⟩, ⟨144, 0⟩], ⟨325056, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 61⟩, ⟨0, 45⟩], ⟨0, 123120⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [3, 4, 7, 9], [5, 6, 8, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 0⟩], ⟨0, 82800⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 24⟩], ⟨0, 15564⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 4728⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [5, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨45, by decide⟩],
    14134775254479530674266588882545273470990543007953733237393869731742613504⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0097_fast : w150D5Packet0097.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0097_checked : w150D5Packet0097.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0097_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0097_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0097) 96745881600000000 5179392 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0098 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8952, 10628, 11992, 12136, 21092], 18⟩, [⟨![528, 528, 672, 672, 1200], 1⟩, ⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![558, 558, 672, 672, 1140], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 672, 676, 1136], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![534, 534, 660, 672, 1200], 1⟩, ⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![456, 596, 672, 676, 1200], 1⟩, ⟨![526, 526, 672, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 5, 4, 6], ![0, 1, 5, 8, 6], ![0, 1, 2, 5, 8], ![0, 1, 2, 8, 9], ![0, 10, 3, 4, 6], ![0, 10, 3, 7, 6], ![0, 10, 11, 4, 6], ![0, 10, 11, 12, 6], ![0, 10, 12, 7, 6], ![0, 10, 12, 13, 7], ![0, 14, 5, 4, 6], ![0, 14, 5, 8, 6], ![0, 14, 11, 4, 6], ![0, 14, 11, 12, 6], ![0, 14, 15, 8, 6], ![0, 14, 15, 12, 6], ![0, 16, 1, 3, 7], ![0, 16, 10, 3, 7], ![0, 16, 10, 13, 7], ![0, 15, 1, 7, 6], ![0, 15, 1, 8, 6], ![0, 15, 1, 8, 9], ![0, 15, 12, 7, 6], ![0, 15, 12, 13, 7], ![0, 15, 16, 1, 7], ![0, 15, 16, 13, 7], ![0, 15, 16, 1, 9], ![0, 15, 16, 17, 9]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨51, 0⟩], ⟨24192, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 12336⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨15, 0⟩], ⟨5664, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34272, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 15696⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 4416⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 8976⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨9024, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [12, 13, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 18⟩, ⟨0, 10⟩, ⟨0, 0⟩], ⟨0, 33648⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩, ⟨15, 0⟩], ⟨42672, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨566, 0⟩, ⟨301, 0⟩, ⟨255, 0⟩, ⟨255, 0⟩], ⟨800496, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 11⟩, ⟨20, 0⟩, ⟨705, 0⟩], ⟨491424, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨12, 0⟩, ⟨85, 0⟩, ⟨0, 0⟩], ⟨75072, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨51, 0⟩], ⟨45696, 0⟩⟩, [6, 24], [7, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [8, 10, 11, 14, 15, 16, 17, 18, 19], [9, 12, 13, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨1, 0⟩], ⟨0, 2160⟩⟩, [8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1344, 0⟩⟩, [8, 9, 10, 11, 12, 13], [20, 21, 22]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩], ⟨13968, 0⟩⟩, [8, 9, 10, 11, 12, 13], [23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨12, 0⟩], ⟨6336, 0⟩⟩, [10, 14, 15, 16], [11, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨43, 0⟩], ⟨35520, 0⟩⟩, [12, 26], [13, 27]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨31584, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 8⟩], ⟨0, 31296⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨3504, 0⟩⟩, [14, 15, 16, 17, 18, 19], [20, 21, 22]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨35, 0⟩], ⟨25248, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 34⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 112800⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 6⟩, ⟨0, 96⟩, ⟨0, 96⟩], ⟨0, 138000⟩⟩, [20], [21, 22]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨18, 0⟩], ⟨12624, 0⟩⟩, [20, 21, 22], [23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 1⟩], ⟨0, 12480⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨51, 0⟩, ⟨26, 0⟩, ⟨0, 63⟩], ⟨49584, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨1543, 0⟩, ⟨854, 0⟩, ⟨663, 0⟩, ⟨0, 408⟩], ⟨1436976, 0⟩⟩, [23], [25]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨8, 0⟩], ⟨0, 28176⟩⟩, [23, 24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨7344, 0⟩⟩, [23, 24, 25], [28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨13, 0⟩, ⟨45, 0⟩], ⟨35808, 0⟩⟩, [23, 24, 25], [30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨55, 0⟩], ⟨50784, 0⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨20, 0⟩, ⟨57, 0⟩], ⟨53328, 0⟩⟩, [26, 27], [30, 31]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 19⟩, ⟨0, 304⟩, ⟨0, 829⟩], ⟨0, 805200⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨54, 0⟩], ⟨50640, 0⟩⟩, [28, 29], [30, 31]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 153⟩, ⟨455, 0⟩, ⟨1575, 0⟩], ⟨1253280, 0⟩⟩, [30], [31]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 9, 9, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 12, 12, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 12, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [14, 5, 5, 7, 7, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [5, 5, 7, 7, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [18, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [19, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [20, 21, 21, 18, 18, 22, 22, 22, 14, 14, 14, 14, 14, 14, 14, 14, 14], [21, 21, 18, 18, 22, 22, 22, 14, 14, 14, 14, 14, 14, 14, 14, 14], [18, 23, 23, 22, 22, 22, 14, 14, 14, 14, 14, 14, 14, 14, 14], [23, 23, 22, 22, 22, 14, 14, 14, 14, 14, 14, 14, 14, 14], [24, 22, 22, 22, 14, 14, 14, 14, 14, 14, 14, 14, 14], [22, 22, 22, 14, 14, 14, 14, 14, 14, 14, 14, 14], [25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26], [27, 26, 26, 26, 26, 26, 26, 26, 26, 26], [26, 26, 26, 26, 26, 26, 26, 26, 26], [28, 29, 30, 30, 31, 31, 32, 32], [13, 30, 30, 31, 31, 32, 32], [30, 30, 31, 31, 32, 32], [19, 33, 33, 34, 34], [33, 33, 34, 34], [35, 36, 36], [36, 36], [37], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨27, by decide⟩],
    14134775254479530674266588882545251692921656216321490110960708976365273088⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0098_fast : w150D5Packet0098.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0098_checked : w150D5Packet0098.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0098_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0098_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0098) 96745881600000000 129951744 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0099 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5512, 7560, 7960, 8088, 14080], 12⟩, [⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 2, 4], ![0, 1, 8, 7, 4], ![0, 9, 10, 3, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 11, 10, 3, 4], ![0, 11, 6, 3, 4], ![0, 11, 6, 7, 4]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨28, 0⟩], ⟨8520, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 14⟩], ⟨0, 7224⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [0, 1, 2, 10], [3, 4, 5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 6084⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨4, 0⟩], ⟨2784, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 12⟩], ⟨0, 6336⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 2⟩], ⟨11028, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 6996⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 2⟩], ⟨5100, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 7, 8, 8, 8], [9, 8, 8, 8], [8, 8, 8], [10, 10], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨5, by decide⟩],
    14134775254479530674266588882545251692921656216321490701255956385117503488⟩,
  ⟨⟨⟨![6210, 7350, 7968, 8088, 13584], 12⟩, [⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 3, 8, 9], ![0, 7, 3, 9, 4], ![0, 7, 2, 3, 4], ![0, 5, 10, 11, 9], ![0, 5, 10, 8, 9], ![0, 5, 11, 9, 4], ![0, 5, 11, 6, 4], ![0, 5, 3, 8, 9], ![0, 5, 3, 9, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 3828⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨30420, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 27000⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 4488⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 36300⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨84828, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨4488, 0⟩⟩, [6, 8, 9], [7, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨32, 0⟩], ⟨29964, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 49⟩], ⟨0, 44808⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 49⟩, ⟨0, 4⟩], ⟨0, 40128⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [6, 7, 7, 8, 8], [7, 7, 8, 8], [9, 6, 6], [6, 6], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨17, by decide⟩],
    14134775254479530674266588882545251692919060067892071581418994098577080320⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0099_fast : w150D5Packet0099.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0099_checked : w150D5Packet0099.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0099_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0099_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0099) 96745881600000000 21964800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0100 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8648, 10404, 11324, 11460, 19364], 17⟩, [⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![558, 558, 672, 672, 1140], 1⟩, ⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 672, 676, 1136], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 3, 4, 10], ![0, 7, 3, 11, 10], ![0, 7, 12, 9, 4], ![0, 7, 12, 4, 10], ![0, 13, 1, 2, 3], ![0, 13, 7, 8, 3], ![0, 13, 7, 3, 11], ![0, 13, 1, 8, 3], ![0, 13, 14, 2, 3], ![0, 13, 14, 3, 11], ![0, 14, 2, 3, 4], ![0, 14, 2, 5, 4], ![0, 14, 3, 4, 10], ![0, 14, 3, 11, 10], ![0, 14, 15, 5, 4], ![0, 14, 15, 4, 10], ![0, 13, 7, 11, 10], ![0, 13, 7, 12, 10], ![0, 13, 15, 12, 10], ![0, 13, 15, 16, 12], ![0, 13, 14, 11, 10], ![0, 13, 14, 15, 10]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 3372⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [0, 1, 2], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨9, 0⟩], ⟨10776, 0⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 12⟩], ⟨0, 27540⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨24, 0⟩], ⟨15564, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6720⟩⟩, [3, 4, 5, 6, 7, 8], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [3, 4, 5, 6, 7, 8], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 97⟩, ⟨0, 101⟩, ⟨0, 32⟩, ⟨0, 195⟩], ⟨0, 264216⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 147⟩, ⟨0, 159⟩, ⟨0, 98⟩, ⟨0, 153⟩], ⟨0, 341256⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩], ⟨55704, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1788, 0⟩⟩, [9], [12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨51, 0⟩], ⟨25308, 0⟩⟩, [9], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1356, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34272, 0⟩⟩, [9, 10, 11, 12, 13, 14], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨51, 0⟩], ⟨23520, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 52128⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1788⟩⟩, [10, 11], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨51, 0⟩], ⟨21732, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨52128, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨6, 0⟩], ⟨0, 636⟩⟩, [15, 17, 18], [16, 19, 20]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨45, 0⟩, ⟨34, 0⟩, ⟨51, 0⟩], ⟨110280, 0⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨141, 0⟩], ⟨100740, 0⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨45, 0⟩, ⟨83, 0⟩, ⟨0, 96⟩], ⟨43836, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨47, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨77124, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨51, 0⟩], ⟨45696, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨11628, 0⟩⟩, [21, 22, 25], [23, 24, 26]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 50⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 125460⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨34, 0⟩, ⟨102, 0⟩], ⟨34476, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 51⟩], ⟨0, 45696⟩⟩, [23, 24], [25, 26]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 6, 6, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [6, 6, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [13, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [14, 14, 15, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [19, 20, 21, 21, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [20, 21, 21, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [22, 22, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [23, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [24, 25, 25, 26, 26, 27, 27, 27, 27, 27, 27], [25, 25, 26, 26, 27, 27, 27, 27, 27, 27], [28, 24, 24, 27, 27, 27, 27, 27, 27], [24, 24, 27, 27, 27, 27, 27, 27], [29, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27], [30, 31, 31, 32, 32], [31, 31, 32, 32], [33, 34, 34], [34, 34], [31], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨2, by decide⟩],
    14134775254479530674266588882545251692919060067892222697146443728200663040⟩,
  ⟨⟨⟨![3688, 5260, 5300, 5392, 9160], 8⟩, [⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2004⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨6, by decide⟩],
    14134775254479530674266588882545251692919060067892223287441691136952893440⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0100_fast : w150D5Packet0100.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0100_checked : w150D5Packet0100.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0100_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0100_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0100) 96745881600000000 27500544 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0101 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6720, 7416, 9328, 9440, 17496], 14⟩, [⟨![456, 456, 672, 676, 1340], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![456, 456, 668, 676, 1344], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![528, 528, 672, 672, 1200], 1⟩, ⟨![534, 534, 660, 672, 1200], 1⟩, ⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![456, 596, 672, 676, 1200], 1⟩, ⟨![526, 526, 672, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 5, 4, 6], ![0, 1, 5, 6, 8], ![0, 9, 1, 2, 3], ![0, 9, 1, 3, 7], ![0, 9, 10, 3, 7], ![0, 10, 3, 4, 6], ![0, 10, 3, 7, 6], ![0, 10, 11, 4, 6], ![0, 9, 1, 7, 6], ![0, 9, 1, 6, 8], ![0, 9, 11, 6, 8], ![0, 9, 11, 12, 8], ![0, 9, 11, 12, 13], ![0, 9, 12, 1, 8], ![0, 9, 10, 7, 6], ![0, 9, 10, 11, 6]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨1, 0⟩, ⟨24, 0⟩, ⟨36, 0⟩], ⟨56880, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨36, 0⟩], ⟨24336, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨1, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩], ⟨65400, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨1, 0⟩, ⟨58, 0⟩, ⟨36, 0⟩], ⟨95232, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨36, 0⟩], ⟨16584, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 10⟩, ⟨36, 0⟩], ⟨18528, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨18, 0⟩], ⟨9264, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1356, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨36, 0⟩], ⟨25920, 0⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨34, 0⟩, ⟨0, 102⟩], ⟨0, 46104⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨105, 0⟩], ⟨76404, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨38, 0⟩, ⟨3, 0⟩], ⟨30300, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨38, 0⟩, ⟨108, 0⟩], ⟨101280, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨1, 0⟩, ⟨36, 0⟩, ⟨666, 0⟩], ⟨491280, 0⟩⟩, [12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩], ⟨49440, 0⟩⟩, [12, 13], [17]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 17⟩, ⟨0, 192⟩, ⟨18, 0⟩], ⟨0, 116400⟩⟩, [12, 13], [18, 19]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨19, 0⟩, ⟨684, 0⟩, ⟨1944, 0⟩], ⟨1823040, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨108, 0⟩, ⟨3, 0⟩, ⟨703, 0⟩, ⟨1998, 0⟩], ⟨1873680, 0⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 18⟩], ⟨0, 12624⟩⟩, [14, 15, 16], [17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 38⟩, ⟨0, 108⟩], ⟨0, 101280⟩⟩, [14, 15, 16], [18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨54, 0⟩], ⟨50640, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 18⟩, ⟨0, 228⟩, ⟨0, 18⟩], ⟨0, 165840⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨0, 1⟩, ⟨34, 0⟩, ⟨1224, 0⟩], ⟨881280, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [12, 13, 14, 14, 14, 14, 14, 14, 14, 14], [13, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14], [15, 16, 16, 16, 17, 18, 18], [16, 16, 16, 17, 18, 18], [19, 20, 21, 22, 22], [23, 21, 22, 22], [21, 22, 22], [24, 24], [25], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨26, by decide⟩],
    14134775254479530674266588882545240803885914746290659282973271159782506496⟩,
  ⟨⟨⟨![5512, 6396, 7960, 8088, 15244], 12⟩, [⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![456, 456, 668, 676, 1344], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 2, 3, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 9, 4, 5], ![0, 10, 9, 11, 5], ![0, 10, 3, 4, 5], ![0, 10, 3, 5, 6]], [
      ⟨⟨![⟨18, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩, ⟨1, 0⟩], ⟨22032, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 37⟩], ⟨0, 26136⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩, ⟨1, 0⟩], ⟨14280, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [3, 6], [4, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨23400, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩], ⟨15480, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨37, 0⟩], ⟨26136, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 21⟩], ⟨0, 7368⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨888, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨37, 0⟩], ⟨18384, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [4, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨6, by decide⟩],
    14134775254479530674266588882545240803885914746290659873268518568534736896⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0101_fast : w150D5Packet0101.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0101_checked : w150D5Packet0101.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0101_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0101_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0101) 96745881600000000 151093248 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0102 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5496, 5524, 7948, 8088, 16144], 12⟩, [⟨![456, 456, 666, 672, 1350], 1⟩, ⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![456, 456, 668, 676, 1344], 1⟩, ⟨![456, 456, 662, 676, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![457, 457, 660, 676, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![459, 459, 660, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 5, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨888, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨888, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2460⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 5808⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 3348⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 5808⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2460⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 3348⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨5, 0⟩], ⟨204, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨18, by decide⟩],
    14134775254479530674266588882545240803885914746290659910152999516699099136⟩,
  ⟨⟨⟨![3652, 3660, 5288, 5392, 10808], 8⟩, [⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 456, 662, 676, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![457, 457, 660, 676, 1350], 1⟩, ⟨![456, 456, 666, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![459, 459, 660, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨2472, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨1152, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨1152, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨22, by decide⟩],
    14134775254479530674266588882545235359368044011275244496159280608407715840⟩,
  ⟨⟨⟨![5064, 5208, 5328, 6144, 7056], 8⟩, [⟨![660, 660, 660, 786, 834], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![660, 660, 660, 720, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨26, by decide⟩],
    14134775254479530674266542114493532224241648681985339810437697819088257024⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0102_fast : w150D5Packet0102.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0102_checked : w150D5Packet0102.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0102_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0102_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0102) 96745881600000000 216883200 = true := by decide +kernel

end Goldbach.DS7.Finite

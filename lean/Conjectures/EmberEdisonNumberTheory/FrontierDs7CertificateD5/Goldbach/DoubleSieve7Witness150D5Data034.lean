import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data019

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data034 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0205 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6484, 9282, 9346, 9568, 15720], 14⟩, [⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 670, 670, 676, 1128], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 6, 5], ![0, 7, 1, 2, 4], ![0, 7, 1, 4, 5], ![0, 7, 8, 9, 10], ![0, 7, 8, 1, 5], ![0, 7, 8, 10, 5], ![0, 11, 1, 6, 5], ![0, 11, 12, 6, 5], ![0, 11, 12, 10, 5], ![0, 11, 8, 1, 5], ![0, 11, 8, 10, 5], ![0, 11, 8, 9, 10], ![0, 11, 13, 9, 10], ![0, 11, 13, 12, 10]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 8], [3, 4, 5, 6, 7, 11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 9228⟩⟩, [0, 1, 2], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6744⟩⟩, [0, 1, 2], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9684⟩⟩, [3, 4], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 3⟩], ⟨0, 7404⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [3, 4, 5, 6, 7], [13, 14, 15]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨8316, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 15⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 22668⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 28⟩, ⟨0, 20⟩, ⟨0, 15⟩], ⟨0, 51420⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 5⟩], ⟨0, 17748⟩⟩, [8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 32⟩, ⟨0, 16⟩, ⟨0, 15⟩], ⟨0, 53244⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨40, 0⟩, ⟨15, 0⟩], ⟨42300, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 24⟩, ⟨0, 24⟩, ⟨0, 15⟩], ⟨0, 49596⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 10⟩, ⟨0, 5⟩], ⟨0, 16380⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨1368, 0⟩⟩, [14], [15]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3], [0, 5, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8], [5, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8], [9, 9, 7, 7, 7, 7, 7, 8, 8, 8], [10, 7, 7, 7, 7, 7, 8, 8, 8], [7, 7, 7, 7, 7, 8, 8, 8], [11, 11, 1, 1, 12, 12, 12], [13, 14, 14, 12, 12, 12], [14, 14, 12, 12, 12], [15, 12, 12, 12], [12, 12, 12], [16, 16], [17], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨31, by decide⟩],
    14134775043854947337152168718656823514756295852248895515239018233279283200⟩,
  ⟨⟨⟨![4140, 5966, 5994, 6120, 10180], 9⟩, [⟨![456, 670, 670, 676, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 668, 668, 676, 1132], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨5, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩], ⟨8340, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨8340, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨37, by decide⟩],
    14134775043854947337152168718656801736684812912187233859264142600113750016⟩,
  ⟨⟨⟨![3664, 5296, 5344, 5424, 9072], 8⟩, [⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![456, 668, 668, 676, 1132], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2712, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨41, by decide⟩],
    14134775043854947337152168718656801736684812912187384974991592229737332736⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0205_fast : w150D5Packet0205.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0205_checked : w150D5Packet0205.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0205_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0205_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0205) 96745881600000000 7366656 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0206 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2288, 3308, 3316, 3388, 5700], 5⟩, [⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![456, 668, 668, 676, 1132], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨42, by decide⟩],
    14134775043854947337152168718656801736684812912187385565286839638489563136⟩,
  ⟨⟨⟨![7110, 7968, 8016, 9828, 10278], 12⟩, [⟨![660, 660, 660, 810, 810], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![660, 672, 672, 798, 798], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![660, 660, 672, 804, 804], 1⟩, ⟨![660, 660, 660, 786, 834], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 3, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 3, 4], ![0, 7, 10, 9, 4], ![0, 11, 5, 6, 4], ![0, 11, 8, 6, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 21⟩, ⟨0, 4⟩], ⟨0, 7200⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨293, 0⟩, ⟨8, 0⟩, ⟨0, 22⟩], ⟨186120, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨15480, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 11⟩], ⟨0, 990⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 20730⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨4260, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2130⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨1470, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 26⟩], ⟨0, 34260⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [0, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [7, 8, 8, 6, 6, 6], [8, 8, 6, 6, 6], [9, 6, 6, 6], [6, 6, 6], [10, 10], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨54, by decide⟩],
    14134775043854947337152145334631279562454092785237825548811160815545614336⟩,
  ⟨⟨⟨![4212, 5304, 5328, 6732, 7224], 8⟩, [⟨![594, 660, 660, 786, 900], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨2, 0⟩, ⟨0, 19⟩], ⟨0, 34932⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 34932⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨47472, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨2, by decide⟩],
    14134775043854947337152145334630931113310365744251239053213150684897083392⟩,
  ⟨⟨⟨![2352, 3312, 3324, 4488, 4524], 5⟩, [⟨![468, 660, 660, 900, 912], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨3, by decide⟩],
    14134775043854947337152145334630931113310365754154759367496192884056522752⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0206_fast : w150D5Packet0206.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0206_checked : w150D5Packet0206.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0206_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0206_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0206) 96745881600000000 274808832 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0207 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4176, 5304, 5352, 6720, 7248], 8⟩, [⟨![570, 660, 672, 786, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 2, 4]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨38076, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 456⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨12996, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨7, by decide⟩],
    14134775043854947337152145334630931113310365744251314611076872201173991424⟩,
  ⟨⟨⟨![2796, 3972, 4008, 5376, 5448], 6⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨228, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨9, by decide⟩],
    14134775043854947337152145334630931113310365754154834925359914400333430784⟩,
  ⟨⟨⟨![4140, 5328, 5352, 6708, 7272], 8⟩, [⟨![558, 672, 672, 786, 912], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨38076, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 12996⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨13, by decide⟩],
    14134775043854947337152145334630931113310365744251314906223651480619974656⟩,
  ⟨⟨⟨![3240, 4650, 4674, 6264, 6372], 7⟩, [⟨![456, 666, 666, 900, 912], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 1, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2256, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2256, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1356⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨17, by decide⟩],
    14134775043854947337152145334630931113310365754154835220506693679779414016⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0207_fast : w150D5Packet0207.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0207_checked : w150D5Packet0207.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0207_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0207_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0207) 96745881600000000 37573632 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0208 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4518, 5976, 6012, 7380, 8514], 9⟩, [⟨![582, 660, 660, 786, 912], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 5], ![0, 7, 1, 5, 3], ![0, 7, 1, 6, 5], ![0, 7, 8, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 2⟩], ⟨9648, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨9648, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 5376⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨3804, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨23, by decide⟩],
    14134775043854947337152145334630756888738502223758021658424646415295709184⟩,
  ⟨⟨⟨![5556, 7950, 7998, 10230, 11466], 12⟩, [⟨![456, 660, 660, 900, 924], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 666, 666, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 7, 1, 2, 4], ![0, 7, 1, 4, 5], ![0, 7, 8, 2, 4], ![0, 7, 1, 5, 6], ![0, 7, 9, 1, 6], ![0, 7, 9, 10, 6], ![0, 11, 2, 3, 4], ![0, 11, 8, 2, 4]], [
      ⟨⟨![⟨19, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩, ⟨4, 0⟩], ⟨14904, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 9], [3, 4, 5, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3576, 0⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 4⟩], ⟨0, 37344⟩⟩, [0, 1, 2], [9, 10]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 15⟩, ⟨4, 0⟩], ⟨14904, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨11784, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 23004⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2016, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 15252⟩⟩, [3, 4, 5], [9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨3576, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2676⟩⟩, [6, 7, 8], [9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2256, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 3, 3], [4, 1, 1, 1, 2, 2, 2, 3, 3], [1, 1, 1, 2, 2, 2, 3, 3], [5, 6, 7, 7, 7, 8, 8], [6, 7, 7, 7, 8, 8], [7, 7, 7, 8, 8], [9, 9, 10, 10], [11, 10, 10], [10, 10], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨34, by decide⟩],
    14134775043854947337152145334630756888738502233661541972707688614455148544⟩,
  ⟨⟨⟨![3228, 4632, 4668, 5538, 7134], 7⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1242⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨37, by decide⟩],
    14134775043854947337152145334630669776452570473414895348808186081793015808⟩,
  ⟨⟨⟨![2328, 3312, 3324, 4512, 4524], 5⟩, [⟨![480, 660, 660, 900, 900], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨38, by decide⟩],
    14134775043854947337152133642617832466087020124676097637232035636596178944⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0208_fast : w150D5Packet0208.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0208_checked : w150D5Packet0208.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0208_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0208_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0208) 96745881600000000 270231552 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0209 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2304, 3312, 3336, 4512, 4536], 5⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨39, by decide⟩],
    14134775043854947337152133642617832466087020124676173195095757152873086976⟩,
  ⟨⟨⟨![2292, 3312, 3348, 4518, 4530], 5⟩, [⟨![456, 660, 672, 906, 906], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨40, by decide⟩],
    14134775043854947337152133642617832466087020124676154305629843266478276608⟩,
  ⟨⟨⟨![2292, 3318, 3330, 4512, 4548], 5⟩, [⟨![456, 666, 666, 900, 912], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨41, by decide⟩],
    14134775043854947337152133642617832466087020124676173490242536432319070208⟩,
  ⟨⟨⟨![2292, 3306, 3318, 4512, 4572], 5⟩, [⟨![456, 660, 660, 900, 924], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 666, 666, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨42, by decide⟩],
    14134775043854947337152133642617658241515156604182880242443531366994804736⟩,
  ⟨⟨⟨![7392, 7992, 8080, 8096, 11640], 12⟩, [⟨![660, 672, 672, 672, 924], 1⟩, ⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![660, 660, 676, 676, 928], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 3, 5, 4], ![0, 7, 3, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 9, 5, 4], ![0, 7, 9, 10, 4], ![0, 11, 2, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 10, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨35592, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 4728⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨49, 0⟩, ⟨6, 0⟩, ⟨141, 0⟩], ⟨135672, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 41⟩, ⟨47, 0⟩], ⟨6696, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨1320, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 41⟩, ⟨0, 123⟩, ⟨0, 0⟩], ⟨0, 106248⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩], ⟨30216, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩], ⟨1320, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [7, 8, 8, 6, 6, 6], [8, 8, 6, 6, 6], [9, 6, 6, 6], [6, 6, 6], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨54, by decide⟩],
    14134775043854944198601347793368966854183864396796784007260597343240585216⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0209_fast : w150D5Packet0209.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0209_checked : w150D5Packet0209.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0209_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0209_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0209) 96745881600000000 6110208 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0210 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6252, 7992, 8080, 8096, 12780], 12⟩, [⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 3, 5, 4], ![0, 7, 3, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 9, 5, 4], ![0, 7, 9, 10, 4], ![0, 11, 2, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 10, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39444, 0⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 6252⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨50868, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨53, 0⟩], ⟨5172, 0⟩⟩, [3, 4, 5, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 40524⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [5, 7, 7, 6, 6, 6], [7, 7, 6, 6, 6], [8, 6, 6, 6], [6, 6, 6], [1, 1], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨10, by decide⟩],
    14134775043854944198601347793368879741897932636550137383361094810578452480⟩,
  ⟨⟨⟨![6044, 8660, 8756, 8772, 14568], 13⟩, [⟨![456, 672, 676, 676, 1120], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 7, 1, 2, 3], ![0, 7, 1, 3, 6], ![0, 7, 8, 3, 6], ![0, 7, 8, 9, 6], ![0, 7, 10, 1, 6], ![0, 7, 10, 9, 6], ![0, 8, 3, 4, 6], ![0, 8, 11, 4, 6], ![0, 8, 11, 9, 6], ![0, 7, 11, 10, 9], ![0, 7, 11, 12, 10], ![0, 7, 8, 11, 9]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4284, 0⟩⟩, [0, 1, 2], [12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2484, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2484, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨3156, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨1356, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3156, 0⟩⟩, [3, 4, 5, 6, 7, 8], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨672, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩], ⟨8124, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨9, 0⟩], ⟨10824, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨0, 3⟩, ⟨9, 0⟩], ⟨8112, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩], ⟨10140, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 6⟩], ⟨0, 10140⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 9, 9, 9], [6, 6, 7, 7, 8, 8, 8, 9, 9, 9], [7, 10, 10, 8, 8, 8, 9, 9, 9], [10, 10, 8, 8, 8, 9, 9, 9], [11, 8, 8, 8, 9, 9, 9], [8, 8, 8, 9, 9, 9], [12, 12, 13, 13, 13], [14, 13, 13, 13], [13, 13, 13], [15, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨25, by decide⟩],
    14134775043854944198601347793368836185754966756426814070834882791943962624⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0210_fast : w150D5Packet0210.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0210_checked : w150D5Packet0210.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0210_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0210_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0210) 96745881600000000 6150144 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0211 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3688, 5320, 5384, 5400, 9008], 8⟩, [⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 3], ![0, 5, 6, 2, 3], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨4260, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 888⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨1140, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨29, by decide⟩],
    14134775043854944198601347793368836185754966766330334385117924991103401984⟩,
  ⟨⟨⟨![3680, 5312, 5392, 5400, 9016], 8⟩, [⟨![456, 664, 676, 676, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2460, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨4488, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4488⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨33, by decide⟩],
    14134775043854944198601347793368836185754966766330485500845374620726984704⟩,
  ⟨⟨⟨![4128, 5964, 6060, 6072, 10176], 9⟩, [⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![456, 664, 676, 676, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![456, 660, 672, 676, 1136], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 456⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 216⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 444⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 1116⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨39, by decide⟩],
    14134775043854944198601347793368814407683483826268823844870498987561451520⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0211_fast : w150D5Packet0211.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0211_checked : w150D5Packet0211.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0211_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0211_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0211) 96745881600000000 264192 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0212 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7584, 7992, 8088, 9096, 10440], 12⟩, [⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 6, 3, 4, 7], ![0, 6, 3, 8, 7], ![0, 6, 9, 8, 7], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 3, 4, 7], ![0, 10, 3, 8, 7], ![0, 10, 11, 5, 4], ![0, 10, 11, 4, 7]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 27528⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨2, 0⟩], ⟨29100, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨5844, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨41640, 0⟩⟩, [3, 8], [4, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨43212, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨7416, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 32904⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [0, 2, 2, 7, 7], [2, 2, 7, 7], [4, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨51, by decide⟩],
    14134775043854944198601301025317094939006072440361940958161753078449045504⟩,
  ⟨⟨⟨![7408, 7992, 8096, 8920, 10784], 12⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 3, 8, 9], ![0, 7, 3, 9, 4], ![0, 7, 2, 3, 4], ![0, 5, 10, 8, 9], ![0, 5, 10, 11, 9], ![0, 5, 11, 9, 4], ![0, 5, 11, 6, 4], ![0, 5, 3, 8, 9], ![0, 5, 3, 9, 4]], [
      ⟨⟨![⟨47, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨92400, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨0, 22836⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨5412, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨122820, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [3, 6, 7, 10], [4, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5412⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩], ⟨81576, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨106620, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 71676⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨41640, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 45⟩, ⟨0, 39⟩], ⟨0, 111996⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [7, 4, 4, 8, 8], [4, 4, 8, 8], [9, 10, 10], [10, 10], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨63, by decide⟩],
    14134775043854944198601301025317094939006072440362016516025474594725953536⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0212_fast : w150D5Packet0212.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0212_checked : w150D5Packet0212.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0212_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0212_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0212) 96745881600000000 102426624 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0213 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7392, 7968, 8088, 8904, 10848], 12⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 6, 5, 4, 7], ![0, 6, 5, 8, 7], ![0, 6, 9, 8, 7], ![0, 10, 11, 3, 4], ![0, 10, 11, 4, 7], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 5, 4, 7], ![0, 10, 5, 8, 7]], [
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨39180, 0⟩⟩, [0, 8], [1, 9]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨29280, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨2, 0⟩], ⟨29124, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 12⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨164, 0⟩, ⟨47, 0⟩], ⟨198072, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 0⟩, ⟨164, 0⟩, ⟨47, 0⟩], ⟨171012, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨0, 47⟩], ⟨0, 87864⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨29100, 0⟩⟩, [6, 8, 9], [7, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨41, 0⟩, ⟨47, 0⟩], ⟨118884, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨182, 0⟩, ⟨47, 0⟩], ⟨214200, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [7, 8, 8, 9, 9], [8, 8, 9, 9], [0, 7, 7], [7, 7], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨75, by decide⟩],
    14134775043854944198601301025316746489862345399375430020427464464077422592⟩,
  ⟨⟨⟨![7344, 8016, 8088, 8856, 10896], 12⟩, [⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 6, 5, 4, 7], ![0, 6, 5, 8, 7], ![0, 6, 9, 8, 7], ![0, 10, 11, 3, 4], ![0, 10, 11, 4, 7], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 5, 4, 7], ![0, 10, 5, 8, 7]], [
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨8760, 0⟩⟩, [0, 8], [1, 9]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 31560⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨37188, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4044, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨53, 0⟩, ⟨159, 0⟩, ⟨6, 0⟩], ⟨147180, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 0⟩, ⟨106, 0⟩, ⟨0, 47⟩], ⟨4716, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩], ⟨102768, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨29100, 0⟩⟩, [6, 8, 9], [7, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1356⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨47, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨23568, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨47, 0⟩, ⟨135, 0⟩, ⟨0, 0⟩], ⟨118884, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [7, 8, 8, 9, 9], [8, 8, 9, 9], [0, 7, 7], [7, 7], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨1, by decide⟩],
    14134775043854944198601301025316746489862345399375430315574243743523405824⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0213_fast : w150D5Packet0213.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0213_checked : w150D5Packet0213.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0213_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0213_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0213) 96745881600000000 30523392 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0214 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9876, 11996, 12136, 13360, 17432], 18⟩, [⟨![456, 672, 676, 786, 1010], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 5], ![0, 1, 6, 7, 2], ![0, 1, 6, 8, 7], ![0, 1, 9, 2, 4], ![0, 1, 9, 7, 2], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 11, 3, 4], ![0, 10, 11, 12, 4], ![0, 10, 13, 5, 3], ![0, 10, 13, 11, 3], ![0, 14, 1, 3, 4], ![0, 14, 1, 9, 4], ![0, 14, 11, 3, 4], ![0, 14, 11, 12, 4], ![0, 14, 15, 9, 4], ![0, 14, 15, 12, 4], ![0, 15, 9, 2, 4], ![0, 15, 9, 7, 2], ![0, 15, 10, 2, 4], ![0, 15, 10, 12, 4], ![0, 15, 16, 7, 2], ![0, 15, 16, 10, 2], ![0, 14, 10, 11, 12], ![0, 14, 10, 13, 11], ![0, 14, 16, 10, 13], ![0, 14, 16, 17, 13], ![0, 14, 15, 10, 12], ![0, 14, 15, 16, 10]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5070⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 98526⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12336⟩⟩, [0, 1, 2], [3, 5, 6]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨133002, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1914, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨7098, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2590, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 58440⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨5070, 0⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 88386⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨153, 0⟩, ⟨0, 6⟩], ⟨130296, 0⟩⟩, [7, 9, 10], [8, 11, 12]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨204, 0⟩, ⟨0, 2499⟩, ⟨204, 0⟩], ⟨0, 1343556⟩⟩, [7, 8, 11], [9, 10, 12]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨1003, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨871476, 0⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 31560⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨0, 22812⟩⟩, [7, 8, 9, 10, 11, 12], [19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨241836, 0⟩⟩, [7, 8, 9, 10, 11, 12], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨0, 595⟩, ⟨0, 2397⟩, ⟨306, 0⟩], ⟨0, 1731360⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 8508⟩⟩, [13, 15, 16], [14, 17, 18]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35388, 0⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨26880, 0⟩⟩, [13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨1356, 0⟩⟩, [13, 14, 15, 16, 17, 18], [19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨38304, 0⟩⟩, [13, 14, 15, 16, 17, 18], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨765, 0⟩, ⟨0, 4⟩], ⟨547836, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨141, 0⟩, ⟨6, 0⟩], ⟨68448, 0⟩⟩, [19, 21, 22], [20, 23, 24]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨859, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨600744, 0⟩⟩, [19, 20], [21, 22]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨4, 0⟩, ⟨159, 0⟩, ⟨6, 0⟩], ⟨117624, 0⟩⟩, [19, 20], [23, 24]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨48468, 0⟩⟩, [19, 20, 21, 22, 23, 24], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨1624, 0⟩, ⟨0, 2307⟩, ⟨0, 12⟩], ⟨0, 436596⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨282, 0⟩, ⟨2585, 0⟩, ⟨282, 0⟩, ⟨0, 24⟩], ⟨2037480, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩, ⟨6, 0⟩], ⟨147840, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨204, 0⟩, ⟨2703, 0⟩, ⟨204, 0⟩], ⟨2172996, 0⟩⟩, [25, 26], [27, 28]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 731⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨0, 340284⟩⟩, [25, 26], [29, 30]⟩,
      ⟨⟨![⟨318, 0⟩, ⟨2915, 0⟩, ⟨8109, 0⟩, ⟨612, 0⟩], ⟨8066604, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 55⟩, ⟨0, 153⟩, ⟨0, 6⟩], ⟨0, 147840⟩⟩, [27, 28], [29, 30]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨2397, 0⟩, ⟨192, 0⟩], ⟨1877316, 0⟩⟩, [29], [30]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [2, 7, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [9, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [10, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [11, 12, 12, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16], [12, 12, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16], [17, 11, 11, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16], [11, 11, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16], [12, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16], [14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16], [18, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22], [19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22], [20, 18, 18, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22], [18, 18, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22], [23, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22], [21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22], [24, 25, 25, 26, 26, 27, 27, 27, 27, 27, 27], [25, 25, 26, 26, 27, 27, 27, 27, 27, 27], [28, 24, 24, 27, 27, 27, 27, 27, 27], [24, 24, 27, 27, 27, 27, 27, 27], [29, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27], [30, 31, 31, 32, 32], [31, 31, 32, 32], [33, 34, 34], [34, 34], [35], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨9, by decide⟩],
    14134775043854944198601301025316572265290481878882137067775238678199140352⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0214_fast : w150D5Packet0214.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0214_checked : w150D5Packet0214.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0214_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0214_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0214) 96745881600000000 276363264 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0215 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9792, 10656, 10784, 10912, 15456], 16⟩, [⟨![660, 660, 676, 676, 928], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 8, 5, 4], ![0, 1, 8, 4, 6], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 11, 4], ![0, 9, 12, 5, 4], ![0, 9, 12, 11, 4], ![0, 10, 3, 4, 6], ![0, 10, 3, 7, 6], ![0, 10, 13, 7, 6], ![0, 10, 13, 14, 6], ![0, 10, 11, 4, 6], ![0, 10, 11, 14, 6], ![0, 15, 8, 5, 4], ![0, 15, 8, 4, 6], ![0, 15, 12, 5, 4], ![0, 15, 12, 11, 4], ![0, 15, 11, 4, 6], ![0, 15, 11, 14, 6]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33156, 0⟩⟩, [0, 2, 3, 6], [1, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0, 1, 4, 6, 7, 8, 9, 10, 11, 18, 20, 21], [2, 3, 5, 12, 13, 14, 15, 16, 17, 19, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12540⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3396⟩⟩, [0, 1, 2, 3, 4, 5, 18, 19], [6, 7, 8, 9, 10, 11, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 18, 19], [12, 13, 14, 15, 16, 17, 22, 23]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 107892⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 44376⟩⟩, [2, 12], [3, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [6, 7, 10, 20], [8, 9, 11, 21]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 70272⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 44412⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 37116⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 2⟩], ⟨29100, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 3⟩], ⟨0, 15468⟩⟩, [12, 13, 16, 22], [14, 15, 17, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 153⟩, ⟨0, 51⟩], ⟨0, 174204⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨41, 0⟩, ⟨0, 2⟩], ⟨23724, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 41076⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨41, 0⟩, ⟨123, 0⟩, ⟨0, 6⟩], ⟨102192, 0⟩⟩, [14, 15], [16, 17]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9], [7, 7, 8, 8, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9], [10, 11, 11, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9], [11, 11, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9], [7, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9], [1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9], [6, 12, 12, 13, 13, 14, 14, 14, 14, 14, 14], [12, 12, 13, 13, 14, 14, 14, 14, 14, 14], [15, 16, 16, 14, 14, 14, 14, 14, 14], [16, 16, 14, 14, 14, 14, 14, 14], [12, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [1, 3, 3, 4, 4], [3, 3, 4, 4], [7, 1, 1], [1, 1], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨2, by decide⟩],
    14134775043854944198601301025316572265290481878882137086203968353399209984⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0215_fast : w150D5Packet0215.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0215_checked : w150D5Packet0215.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0215_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0215_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0215) 96745881600000000 31666176 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0216 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6832, 9328, 9440, 10114, 14686], 14⟩, [⟨![456, 672, 676, 782, 1014], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 4, 5], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 4, 5], ![0, 9, 10, 2, 5], ![0, 11, 1, 2, 5], ![0, 11, 1, 8, 5], ![0, 11, 10, 2, 5], ![0, 12, 8, 4, 5], ![0, 12, 8, 7, 4], ![0, 12, 11, 8, 5], ![0, 12, 11, 10, 5], ![0, 12, 9, 4, 5], ![0, 12, 9, 10, 5], ![0, 12, 9, 11, 10], ![0, 12, 9, 13, 11]], [
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨47844, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 1, 4, 12], [2, 3, 5, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨7164, 0⟩⟩, [0, 1, 6, 7, 8], [4, 5, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13], [6, 7, 8, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13], [9, 10, 11, 14, 15]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨87744, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 31776⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨53268, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 23256⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 18084⟩⟩, [6, 7, 16], [8, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1356⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨4908, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨25308, 0⟩⟩, [9, 10, 14], [11, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨30216, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨92916, 0⟩⟩, [12, 13], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨1356, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35388, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨12336, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨46812, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 10, 10, 10, 2, 2, 2, 2, 2, 2, 2, 2], [9, 10, 10, 10, 2, 2, 2, 2, 2, 2, 2, 2], [10, 10, 10, 2, 2, 2, 2, 2, 2, 2, 2], [11, 12, 13, 13, 13, 13, 13, 13, 13, 13], [12, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13], [1, 4, 4, 3, 3, 14, 14], [4, 4, 3, 3, 14, 14], [12, 15, 15, 16, 16], [15, 15, 16, 16], [9, 17, 17], [17, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨22, by decide⟩],
    14134775043854944198601301025316485153004550118635490443875736145537007616⟩,
  ⟨⟨⟨![5512, 7960, 8088, 8860, 12780], 12⟩, [⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 6, 7, 3, 4], ![0, 6, 7, 4, 8], ![0, 6, 9, 7, 8], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 7, 3, 4], ![0, 10, 7, 4, 8], ![0, 10, 11, 5, 4], ![0, 10, 11, 4, 8]], [
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨24576, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 58236⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 44376⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 51216⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨31056, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 34932⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 888⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨19836, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 33156⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [0, 7, 7, 8, 8], [7, 7, 8, 8], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨34, by decide⟩],
    14134775043854944198601301025316485153004550128539010758158778344696446976⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0216_fast : w150D5Packet0216.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0216_checked : w150D5Packet0216.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0216_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0216_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0216) 96745881600000000 143425536 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0217 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9616, 12644, 12808, 12964, 20368], 19⟩, [⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 1, 6, 7, 5], ![0, 1, 8, 4, 5], ![0, 1, 8, 7, 5], ![0, 1, 8, 9, 6], ![0, 1, 8, 6, 7], ![0, 2, 10, 3, 4], ![0, 2, 10, 4, 5], ![0, 2, 10, 11, 5], ![0, 12, 1, 6, 2], ![0, 12, 1, 9, 6], ![0, 12, 13, 6, 2], ![0, 12, 13, 14, 2], ![0, 12, 15, 1, 2], ![0, 12, 15, 14, 2], ![0, 13, 6, 2, 5], ![0, 13, 6, 7, 5], ![0, 13, 2, 11, 5], ![0, 13, 16, 7, 5], ![0, 13, 16, 11, 5], ![0, 13, 16, 17, 11], ![0, 13, 14, 2, 11], ![0, 13, 14, 17, 11], ![0, 18, 1, 2, 3], ![0, 18, 2, 10, 3], ![0, 18, 2, 10, 11], ![0, 18, 15, 1, 2], ![0, 18, 15, 14, 2], ![0, 18, 14, 2, 11], ![0, 18, 14, 17, 11]], [
      ⟨⟨![⟨24, 0⟩, ⟨181, 0⟩, ⟨165, 0⟩, ⟨165, 0⟩], ⟨356316, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨61, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩], ⟨116508, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨181, 0⟩, ⟨189, 0⟩, ⟨165, 0⟩], ⟨372540, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨424, 0⟩, ⟨3229, 0⟩, ⟨3229, 0⟩, ⟨2821, 0⟩], ⟨6464316, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 63⟩, ⟨0, 63⟩, ⟨0, 55⟩], ⟨0, 125940⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3396⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 25], [11, 12, 13, 14, 15, 16, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 25], [17, 18, 19, 20, 21, 22, 23, 24, 30, 31]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 123300⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨11, 0⟩, ⟨77, 0⟩, ⟨26, 0⟩], ⟨78036, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩, ⟨3, 0⟩], ⟨11508, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨59, 0⟩, ⟨263, 0⟩, ⟨59, 0⟩], ⟨261204, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩], ⟨0, 14028⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨16392, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 50868⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [8, 11, 12, 13, 14, 15, 16, 26, 28, 29], [9, 10, 17, 18, 19, 20, 21, 22, 23, 24, 27, 30, 31]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨61, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨47760, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 53⟩, ⟨0, 0⟩], ⟨0, 33360⟩⟩, [8, 9, 10], [17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [8, 9, 10, 13, 19, 21], [14, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 59⟩, ⟨0, 169⟩, ⟨0, 55⟩], ⟨0, 192660⟩⟩, [9, 17, 18], [10, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨104, 0⟩, ⟨53, 0⟩], ⟨108600, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [11, 12, 15, 26, 27, 28], [13, 14, 16, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 74124⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 16392⟩⟩, [11, 12, 13, 14, 15, 16], [25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29304, 0⟩⟩, [13, 14, 17, 18, 19, 20, 21, 22, 23, 24], [15, 16, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 43⟩, ⟨2, 0⟩], ⟨0, 35148⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 3⟩], ⟨0, 15468⟩⟩, [17, 18], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 157⟩, ⟨0, 55⟩], ⟨0, 181908⟩⟩, [17, 18], [23, 24]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 49⟩, ⟨0, 159⟩, ⟨0, 0⟩], ⟨0, 136380⟩⟩, [19], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 11256⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 61⟩], ⟨0, 60336⟩⟩, [20], [22]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨40524, 0⟩⟩, [20, 21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 3⟩], ⟨0, 7404⟩⟩, [23, 30], [24, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 660⟩⟩, [25], [26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [26, 27], [28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [8, 9, 9, 10, 10, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [11, 12, 12, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [12, 12, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [13, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17], [18, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17], [15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17], [19, 20, 20, 21, 21, 14, 14, 14, 14, 14, 14, 14, 14, 22, 22, 22, 22, 22, 22, 22], [20, 20, 21, 21, 14, 14, 14, 14, 14, 14, 14, 14, 22, 22, 22, 22, 22, 22, 22], [17, 23, 23, 14, 14, 14, 14, 14, 14, 14, 14, 22, 22, 22, 22, 22, 22, 22], [23, 23, 14, 14, 14, 14, 14, 14, 14, 14, 22, 22, 22, 22, 22, 22, 22], [20, 14, 14, 14, 14, 14, 14, 14, 14, 22, 22, 22, 22, 22, 22, 22], [14, 14, 14, 14, 14, 14, 14, 14, 22, 22, 22, 22, 22, 22, 22], [24, 18, 25, 25, 25, 26, 26, 23, 23, 23, 23, 23, 23, 23], [18, 25, 25, 25, 26, 26, 23, 23, 23, 23, 23, 23, 23], [27, 27, 27, 17, 17, 23, 23, 23, 23, 23, 23, 23], [28, 29, 30, 30, 23, 23, 23, 23, 23, 23, 23], [17, 30, 30, 23, 23, 23, 23, 23, 23, 23], [30, 30, 23, 23, 23, 23, 23, 23, 23], [31, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23], [32, 32, 5, 5, 6, 6], [14, 33, 33, 20, 20], [33, 33, 20, 20], [20, 14, 14], [14, 14], [31], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨25, by decide⟩],
    14134775043854944198601301025316485153004550118635490462304465820737077248⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0217_fast : w150D5Packet0217.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0217_checked : w150D5Packet0217.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0217_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0217_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0217) 96745881600000000 33441792 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0218 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3688, 5300, 5392, 5512, 8908], 8⟩, [⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 2, 6, 5], ![0, 7, 1, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨29, by decide⟩],
    14134775043854944198601301025316485153004550128539010776587508019896516608⟩,
  ⟨⟨⟨![6472, 9328, 9440, 9500, 15660], 14⟩, [⟨![456, 672, 676, 676, 1120], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 5], ![0, 1, 6, 5, 7], ![0, 1, 8, 5, 3], ![0, 1, 8, 5, 7], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 9, 10, 3, 4], ![0, 11, 1, 3, 4], ![0, 11, 1, 8, 3], ![0, 11, 10, 3, 4], ![0, 9, 8, 5, 3], ![0, 9, 8, 5, 7], ![0, 9, 12, 13, 8], ![0, 9, 12, 11, 8], ![0, 9, 13, 8, 7], ![0, 9, 11, 8, 3], ![0, 9, 11, 10, 3]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨0, 3396⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨3372, 0⟩⟩, [0, 1, 9], [4, 5, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4284, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨220, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2932, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2028, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1356⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨6096, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3156, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩], ⟨10140, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨8, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩], ⟨14196, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [12, 13], [16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [12, 13, 14], [15, 17, 18]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 4056⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 3⟩], ⟨0, 10140⟩⟩, [14, 15], [17, 18]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 8⟩, ⟨0, 4⟩], ⟨0, 12168⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 8⟩, ⟨0, 12⟩, ⟨0, 9⟩], ⟨0, 22308⟩⟩, [17], [18]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5], [8, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11], [9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11], [2, 12, 13, 13, 13, 13, 13, 13, 13], [12, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13], [14, 15, 15, 16, 17, 17], [15, 15, 16, 17, 17], [17, 18, 19, 19], [18, 19, 19], [20, 20], [21], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨48, by decide⟩],
    14134775043854944198601301025316441596861584238512167149778253802102587392⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0218_fast : w150D5Packet0218.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0218_checked : w150D5Packet0218.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0218_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0218_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0218) 96745881600000000 1241088 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0219 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6432, 9288, 9432, 9548, 15700], 14⟩, [⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 5, 3, 6], ![0, 1, 5, 6, 7], ![0, 1, 8, 3, 4], ![0, 1, 8, 3, 6], ![0, 9, 10, 2, 5], ![0, 9, 11, 10, 5], ![0, 9, 11, 12, 5], ![0, 13, 1, 8, 6], ![0, 13, 1, 6, 7], ![0, 13, 9, 11, 12], ![0, 13, 9, 1, 7], ![0, 13, 9, 12, 7], ![0, 9, 1, 2, 5], ![0, 9, 1, 5, 7], ![0, 9, 12, 5, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3820⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1132, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0, 1, 2, 3, 4, 5, 9, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4276⟩⟩, [0, 1, 2, 3, 4, 5], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 8⟩, ⟨0, 12⟩, ⟨0, 3⟩], ⟨0, 18204⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2012⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2924, 0⟩⟩, [6, 7, 8], [14, 15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨912, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9684⟩⟩, [9, 10], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩], ⟨2012, 0⟩⟩, [9, 10, 11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨8316, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 15⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 22668⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩], ⟨0, 1100⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4936⟩⟩, [14, 15], [16]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [6, 7, 7, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [7, 7, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [1, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [8, 8, 9, 9, 9, 9, 9, 10, 10, 10], [11, 9, 9, 9, 9, 9, 10, 10, 10], [9, 9, 9, 9, 9, 10, 10, 10], [12, 3, 13, 13, 14, 14, 14], [3, 13, 13, 14, 14, 14], [15, 15, 14, 14, 14], [16, 14, 14, 14], [14, 14, 14], [17, 18], [18], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨1, by decide⟩],
    14134775043854944198601301025316441596861584248415687464061296001262026752⟩,
  ⟨⟨⟨![4124, 5960, 6072, 6104, 10140], 9⟩, [⟨![456, 664, 676, 676, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3812⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2460⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4488⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 3136⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨7, by decide⟩],
    14134775043854944198601301025316441596861584248415838579788745630885609472⟩,
  ⟨⟨⟨![3660, 5292, 5392, 5420, 9036], 8⟩, [⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 664, 676, 676, 1128], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2484, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨1808, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨11, by decide⟩],
    14134775043854944198601301025316419818790101308354176923813869997720076288⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0219_fast : w150D5Packet0219.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0219_checked : w150D5Packet0219.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0219_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0219_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0219) 96745881600000000 1333248 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0220 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9440, 10656, 10784, 13080, 13640], 16⟩, [⟨![660, 672, 672, 798, 798], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 660, 672, 804, 804], 1⟩, ⟨![660, 660, 676, 802, 802], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 4, 7], ![0, 1, 5, 4, 7], ![0, 1, 5, 7, 8], ![0, 9, 6, 3, 4], ![0, 9, 6, 4, 7], ![0, 9, 10, 4, 7], ![0, 9, 10, 11, 7], ![0, 9, 12, 6, 7], ![0, 9, 12, 11, 7], ![0, 10, 5, 4, 7], ![0, 10, 5, 7, 8], ![0, 10, 13, 5, 8], ![0, 10, 13, 14, 8], ![0, 10, 11, 7, 8], ![0, 10, 11, 14, 8], ![0, 15, 1, 6, 7], ![0, 15, 1, 7, 8], ![0, 15, 12, 6, 7], ![0, 15, 12, 11, 7], ![0, 15, 11, 7, 8], ![0, 15, 11, 14, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 2, 3, 6, 7, 8, 9, 10, 11, 18, 20, 21], [1, 4, 5, 12, 13, 14, 15, 16, 17, 19, 22, 23]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 319⟩, ⟨0, 34⟩, ⟨0, 30⟩], ⟨0, 258516⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨935, 0⟩, ⟨0, 30⟩], ⟨609708, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 7164⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9306⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨947, 0⟩, ⟨2805, 0⟩, ⟨0, 90⟩], ⟨2457444, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 13⟩, ⟨880, 0⟩, ⟨0, 26⟩], ⟨565836, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨48, 0⟩, ⟨2, 0⟩], ⟨35844, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 26⟩], ⟨0, 25524⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 126⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 78⟩], ⟨0, 104100⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 8316⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨27528, 0⟩⟩, [10, 20], [11, 21]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨2633, 0⟩, ⟨8133, 0⟩, ⟨0, 234⟩], ⟨7079700, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨53, 0⟩, ⟨153, 0⟩, ⟨6, 0⟩], ⟨147180, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨63, 0⟩, ⟨0, 39⟩], ⟨21870, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2814⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 18⟩], ⟨0, 25140⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 3⟩], ⟨0, 11130⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨41640, 0⟩⟩, [16, 22], [17, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7416⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨32904, 0⟩⟩, [18, 19], [22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10], [8, 8, 9, 9, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10], [11, 12, 12, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10], [12, 12, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10], [13, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10], [0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10], [14, 15, 15, 16, 16, 17, 17, 17, 17, 17, 17], [15, 15, 16, 16, 17, 17, 17, 17, 17, 17], [18, 19, 19, 17, 17, 17, 17, 17, 17], [19, 19, 17, 17, 17, 17, 17, 17], [20, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17], [0, 21, 21, 22, 22], [21, 21, 22, 22], [13, 0, 0], [0, 0], [20], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨3, by decide⟩],
    14134775043854944198601277641290897644559381181404617497633438583528357888⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0220_fast : w150D5Packet0220.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0220_checked : w150D5Packet0220.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0220_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0220_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0220) 96745881600000000 167915520 = true := by decide +kernel

end Goldbach.DS7.Finite

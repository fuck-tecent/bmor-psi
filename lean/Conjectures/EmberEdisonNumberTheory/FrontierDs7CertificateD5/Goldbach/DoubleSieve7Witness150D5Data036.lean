import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data020
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data021

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data036 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0236 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5798, 8008, 8438, 10056, 10900], 12⟩, [⟨![456, 672, 774, 786, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 2, 3, 4], ![0, 5, 8, 7, 4], ![0, 5, 8, 2, 4], ![0, 5, 8, 9, 7], ![0, 10, 1, 2, 4], ![0, 10, 11, 9, 7], ![0, 10, 8, 7, 4], ![0, 10, 8, 2, 4], ![0, 10, 8, 9, 7]], [
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨38076, 0⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨53724, 0⟩⟩, [0], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨20112, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨12996, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨44412, 0⟩⟩, [1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 103428⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨64524, 0⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [4, 9], [5, 10]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨39696, 0⟩⟩, [4, 9], [6, 11]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨62952, 0⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨52152, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨5400, 0⟩⟩, [7], [9, 10, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨108144, 0⟩⟩, [8], [9, 10, 11]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [2, 3, 4, 4, 4, 5, 5, 5, 5, 5], [3, 4, 4, 4, 5, 5, 5, 5, 5], [6, 6, 6, 5, 5, 5, 5, 5], [7, 8, 5, 5, 5, 5, 5], [9, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5], [10, 11, 11, 11], [12, 12, 12], [7, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨7, by decide⟩],
    14134775043854942629325843794620358236468298338501502829457068132594089984⟩,
  ⟨⟨⟨![2288, 3316, 3388, 4456, 4552], 5⟩, [⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨8, by decide⟩],
    14134775043854942629325843794620358236468298348405023143740110331753529344⟩,
  ⟨⟨⟨![5696, 7984, 8336, 9836, 11348], 12⟩, [⟨![456, 672, 676, 786, 1010], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 672, 774, 786, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 4, 6], ![0, 7, 5, 4, 6], ![0, 7, 8, 9, 10], ![0, 7, 11, 4, 6], ![0, 7, 11, 9, 6], ![0, 7, 11, 9, 10], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 11, 3, 4]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨0, 20112⟩⟩, [0, 8], [1, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨4, 0⟩], ⟨0, 54588⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨93576, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2], [8, 9, 10]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨935, 0⟩, ⟨102, 0⟩, ⟨4, 0⟩], ⟨746928, 0⟩⟩, [3, 5], [4, 7]⟩,
      ⟨⟨![⟨2805, 0⟩, ⟨2805, 0⟩, ⟨306, 0⟩, ⟨110, 0⟩], ⟨3457356, 0⟩⟩, [3], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 55⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 48468⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 41016⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨306, 0⟩, ⟨2805, 0⟩, ⟨306, 0⟩, ⟨110, 0⟩], ⟨2317812, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨43752, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨157272, 0⟩⟩, [8, 9], [10]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 5, 6, 6, 6], [7, 7, 7, 6, 6, 6], [8, 4, 6, 6, 6], [9, 6, 6, 6], [6, 6, 6], [0, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨19, by decide⟩],
    14134775043854942629325843794620184011896434818008209581658063067269824512⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0236_fast : w150D5Packet0236.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0236_checked : w150D5Packet0236.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0236_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0236_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0236) 96745881600000000 1528200192 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0237 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3664, 5296, 5424, 6712, 7704], 8⟩, [⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 3], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 44412⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 102144⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 78888⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨23, by decide⟩],
    14134775043854942629325843794620184011896434827911729895941105266429263872⟩,
  ⟨⟨⟨![2288, 3308, 3388, 3938, 5078], 5⟩, [⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨24, by decide⟩],
    14134775043854942629325843794620096899610503067665083272041602733767131136⟩,
  ⟨⟨⟨![2288, 3308, 3388, 4504, 4512], 5⟩, [⟨![456, 660, 676, 904, 904], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨25, by decide⟩],
    14134775043854942629325832102607259589244952718926342228863259918452391936⟩,
  ⟨⟨⟨![4812, 6648, 7946, 8078, 8516], 10⟩, [⟨![456, 660, 828, 828, 828], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 660, 792, 792, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![456, 672, 824, 824, 824], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![456, 672, 786, 843, 843], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![456, 660, 786, 849, 849], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 1], ![0, 8, 1, 3, 4], ![0, 8, 9, 1, 4], ![0, 8, 9, 7, 1], ![0, 8, 6, 7, 1]], [
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨6732, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 5⟩, ⟨7, 0⟩], ⟨9468, 0⟩⟩, [0], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 6276⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨21, 0⟩, ⟨0, 15⟩, ⟨21, 0⟩], ⟨19740, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨19740, 0⟩⟩, [2], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨21, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨19740, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨21, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨19740, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1], [2, 2, 2, 2], [3, 3, 4], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨31, by decide⟩],
    14134775043854941844688126871285611206138347478529768127647954539397513216⟩,
  ⟨⟨⟨![2292, 3312, 3936, 3948, 4512], 5⟩, [⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 660, 792, 792, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨32, by decide⟩],
    14134775043854941844688126871285262756994620437543181632049944408748982272⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0237_fast : w150D5Packet0237.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0237_checked : w150D5Packet0237.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0237_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0237_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0237) 96745881600000000 337766400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0238 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4896, 5384, 5392, 5400, 7728], 8⟩, [⟨![660, 672, 672, 672, 924], 1⟩, ⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨35592, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨1320, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨1320, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨36, by decide⟩],
    14134774938542652530044161095450939170513432077901688606711486088929607680⟩,
  ⟨⟨⟨![4104, 5384, 5392, 5400, 8520], 8⟩, [⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39444, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨5172, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨53, 0⟩], ⟨5172, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨40, by decide⟩],
    14134774938542652530044161095450852058227500317655041982811983556267474944⟩,
  ⟨⟨⟨![3216, 4708, 4716, 4724, 7836], 7⟩, [⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![456, 672, 676, 676, 1120], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 456⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 456⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨43, by decide⟩],
    14134774938542652530044161095450808502084534437531718670285771537632985088⟩,
  ⟨⟨⟨![5666, 6060, 6072, 6800, 7802], 9⟩, [⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 32904⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨34476, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨2892, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨49, by decide⟩],
    14134774938542652530044114327399067255335640121466845557612641824138067968⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0238_fast : w150D5Packet0238.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0238_checked : w150D5Packet0238.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0238_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0238_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0238) 96745881600000000 20474880 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0239 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4912, 5384, 5400, 5920, 7184], 8⟩, [⟨![660, 672, 676, 692, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨93744, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨124164, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨92580, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨1, by decide⟩],
    14134774938542652530044114327399067255335640121466921115476363340414976000⟩,
  ⟨⟨⟨![4904, 5392, 5400, 5912, 7192], 8⟩, [⟨![660, 676, 676, 688, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 2, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨97800, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨97800, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 128220⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨5, by decide⟩],
    14134774938542652530044114327399067255335640121466921410623142619860959232⟩,
  ⟨⟨⟨![7320, 8080, 8096, 8832, 10872], 12⟩, [⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 7, 3, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 5, 3], ![0, 10, 11, 7, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 33156⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨53, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨33156, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨136428, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨196, 0⟩, ⟨55, 0⟩], ⟨235800, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 34500⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨2700, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨53, 0⟩], ⟨135084, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨53, 0⟩, ⟨188, 0⟩, ⟨53, 0⟩], ⟨230400, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34500⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨44580, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨17, by decide⟩],
    14134774938542652530044114327398718806191913080480334915025132489212428288⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0239_fast : w150D5Packet0239.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0239_checked : w150D5Packet0239.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0239_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0239_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0239) 96745881600000000 6672384 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0240 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7596, 9428, 9448, 10356, 13572], 14⟩, [⟨![456, 676, 676, 786, 1006], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![456, 676, 676, 778, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![456, 672, 676, 786, 1010], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 3], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 7, 8, 9], ![0, 10, 11, 7, 8], ![0, 10, 11, 12, 8], ![0, 13, 1, 3, 4], ![0, 13, 1, 6, 3], ![0, 13, 8, 3, 4], ![0, 13, 8, 9, 4], ![0, 13, 10, 1, 4], ![0, 13, 10, 9, 4], ![0, 13, 10, 8, 9], ![0, 13, 10, 12, 8]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 65166⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨134118, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2594, 0⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 2601⟩, ⟨204, 0⟩, ⟨204, 0⟩], ⟨0, 1409868⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨243156, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [3, 4, 5], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨204, 0⟩, ⟨0, 2601⟩, ⟨204, 0⟩], ⟨0, 1409868⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨204, 0⟩, ⟨2601, 0⟩, ⟨204, 0⟩], ⟨2106684, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 36960⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 64254⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨98730, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1918, 0⟩⟩, [9, 10], [15, 16]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨0, 0⟩, ⟨0, 2499⟩, ⟨204, 0⟩], ⟨0, 1480644⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨173292, 0⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35388, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨36960, 0⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨0, 0⟩, ⟨2703, 0⟩, ⟨204, 0⟩], ⟨2035908, 0⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [8, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [11, 10, 10, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10, 10, 10], [12, 13, 13, 14, 14, 15, 15], [13, 13, 14, 14, 15, 15], [16, 17, 17, 18, 18], [17, 17, 18, 18], [19, 20, 20], [20, 20], [21], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨2, by decide⟩],
    14134774938542652530044114327398544581620049559987041667226127423888162816⟩,
  ⟨⟨⟨![6102, 6728, 6744, 6784, 9642], 10⟩, [⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 2, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨70272, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 104544⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 33156⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨105660, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 51⟩, ⟨47, 0⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨37116, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨10, by decide⟩],
    14134774938542652530044114327398544581620049559987041685654857099088232448⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0240_fast : w150D5Packet0240.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0240_checked : w150D5Packet0240.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0240_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0240_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0240) 96745881600000000 51615744 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0241 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4410, 6060, 6072, 6426, 9432], 9⟩, [⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![456, 676, 676, 778, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 1, 2, 3], ![0, 7, 1, 6, 2], ![0, 7, 8, 2, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨33360, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨4260, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨16, by decide⟩],
    14134774938542652530044114327398457469334117799740395043326624891226030080⟩,
  ⟨⟨⟨![5094, 6728, 6744, 6784, 10650], 10⟩, [⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 6], ![0, 1, 3, 4, 6], ![0, 7, 8, 2, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 4, 6], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩], ⟨74124, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 108396⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 104⟩, ⟨0, 53⟩], ⟨0, 108600⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨106, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨113364, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 53⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨0, 4968⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨44820, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨24, by decide⟩],
    14134774938542652530044114327398457469334117799740395061755354566426099712⟩,
  ⟨⟨⟨![3204, 4708, 4720, 4744, 7824], 7⟩, [⟨![456, 672, 676, 676, 1120], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2484⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨27, by decide⟩],
    14134774938542652530044114327398413913191151919617071749229142547791609856⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0241_fast : w150D5Packet0241.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0241_checked : w150D5Packet0241.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0241_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0241_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0241) 96745881600000000 25893888 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0242 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7038, 8080, 8096, 9796, 10190], 12⟩, [⟨![660, 672, 672, 798, 798], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 676, 676, 794, 794], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 4, 6], ![0, 7, 5, 2, 4], ![0, 7, 5, 4, 6], ![0, 7, 8, 4, 6], ![0, 7, 8, 9, 6], ![0, 7, 10, 5, 6], ![0, 7, 10, 9, 6], ![0, 11, 1, 5, 6], ![0, 11, 10, 5, 6], ![0, 11, 10, 9, 6]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨935, 0⟩, ⟨0, 30⟩], ⟨609708, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9306⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 931⟩, ⟨935, 0⟩, ⟨0, 30⟩], ⟨0, 18612⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 2797⟩, ⟨2703, 0⟩, ⟨0, 94⟩], ⟨0, 132900⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨4260, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩], ⟨0, 66450⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2814⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 18⟩], ⟨0, 25140⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 1470⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [7, 10], [8, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨32904, 0⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [11, 11], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨7, by decide⟩],
    14134774938542652530044090943372869960888948862509522097084327329217380352⟩,
  ⟨⟨⟨![4100, 5384, 5400, 6732, 7184], 8⟩, [⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 4, 7], ![0, 5, 6, 2, 4]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨53, 0⟩], ⟨108396, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩], ⟨146928, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 53⟩], ⟨0, 109968⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨11, by decide⟩],
    14134774938542652530044090943372869960888948862509597654948048845494288384⟩,
  ⟨⟨⟨![2284, 3364, 3376, 4486, 4490], 5⟩, [⟨![456, 672, 676, 898, 898], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨12, by decide⟩],
    14134774938542652530044090943372869960888948862509578765482134959099478016⟩,
  ⟨⟨⟨![4088, 5392, 5400, 6728, 7192], 8⟩, [⟨![456, 676, 676, 892, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 3], ![0, 5, 6, 2, 3]], [
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨53, 0⟩, ⟨55, 0⟩], ⟨109056, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 39444⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 0⟩], ⟨912, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨16, by decide⟩],
    14134774938542652530044090943372869960888948862509597950094828124940271616⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0242_fast : w150D5Packet0242.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0242_checked : w150D5Packet0242.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0242_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0242_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0242) 96745881600000000 29457408 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0243 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6096, 8080, 8096, 10056, 10872], 12⟩, [⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![456, 676, 676, 880, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 676, 676, 892, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨30672, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨49500, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4716, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨57, 0⟩, ⟨2, 0⟩], ⟨40104, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨2700, 0⟩⟩, [4, 6, 7, 8], [5, 9, 10, 11]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨53, 0⟩, ⟨41, 0⟩, ⟨47, 0⟩], ⟨129636, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨57, 0⟩, ⟨2, 0⟩], ⟨4488, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨135036, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [3, 6, 6, 5, 5], [6, 6, 5, 5], [5, 7, 7], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨28, by decide⟩],
    14134774938542652530044090943372521511745221821523011454496817994291740672⟩,
  ⟨⟨⟨![4398, 6060, 6072, 7368, 8502], 9⟩, [⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 676, 676, 880, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![456, 676, 676, 786, 1006], 1⟩, ⟨![456, 672, 676, 786, 1010], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 30672⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29100, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨0, 2484⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨34, by decide⟩],
    14134774938542652530044090943372347287173358301029718206697812928967475200⟩,
  ⟨⟨⟨![6416, 6744, 7460, 7644, 7736], 10⟩, [⟨![660, 672, 756, 756, 756], 1⟩, ⟨![1980, 2028, 2264, 2264, 2264], 3⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 739, 739, 786], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 4, 7], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 15768⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨31584, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨51, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨45984, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨0, by decide⟩],
    14134774938542650960768680480729573194675738396571654366078279869897113600⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0243_fast : w150D5Packet0243.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0243_checked : w150D5Packet0243.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0243_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0243_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0243) 96745881600000000 77744128 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0244 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5096, 5392, 5828, 6012, 6472], 8⟩, [⟨![660, 676, 739, 739, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 4, 7], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨23472, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 29100⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 23472⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨4, by decide⟩],
    14134774938542650960768680480728876296388284314598481374882259608600051712⟩,
  ⟨⟨⟨![7552, 8088, 8404, 9064, 10092], 12⟩, [⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 6, 2, 5], ![0, 7, 8, 2, 5], ![0, 7, 8, 9, 2], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 11, 2, 3], ![0, 10, 11, 9, 2], ![0, 10, 8, 2, 5], ![0, 10, 8, 9, 2]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 29100⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 27528⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 47⟩, ⟨0, 8⟩], ⟨0, 111540⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 14916⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨27528, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 13344⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 105252⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 38532⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 2, 2], [7, 7, 2, 2], [8, 0, 0], [0, 0], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨16, by decide⟩],
    14134774938542650960768680480728876296388284319550241532023780708129439744⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0244_fast : w150D5Packet0244.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0244_checked : w150D5Packet0244.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0244_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0244_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0244) 96745881600000000 623990784 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0245 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8370, 9432, 9956, 10338, 12304], 14⟩, [⟨![456, 676, 786, 786, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 3, 6, 5], ![0, 1, 3, 7, 6], ![0, 1, 3, 4, 8], ![0, 1, 3, 7, 8], ![0, 9, 10, 3, 5], ![0, 9, 3, 6, 5], ![0, 9, 3, 7, 6], ![0, 9, 11, 10, 5], ![0, 9, 11, 6, 5], ![0, 9, 3, 4, 8], ![0, 9, 3, 7, 8], ![0, 9, 12, 4, 8], ![0, 13, 1, 7, 6], ![0, 13, 1, 7, 8], ![0, 13, 9, 7, 6], ![0, 13, 9, 11, 6], ![0, 13, 9, 7, 8], ![0, 13, 9, 12, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 55⟩], ⟨0, 6288⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 2679⟩, ⟨0, 0⟩, ⟨0, 204⟩], ⟨0, 2014212⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 57⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 42588⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 102⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 170556⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2704⟩⟩, [0, 1, 2, 3, 4, 5], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 57⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 41016⟩⟩, [0, 1, 2, 3, 4, 5], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 228⟩, ⟨0, 55⟩, ⟨47, 0⟩], ⟨0, 164064⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨57, 0⟩, ⟨0, 45⟩, ⟨57, 0⟩], ⟨48876, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨101604, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 2704⟩⟩, [6], [9, 10]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 105252⟩⟩, [6, 7, 8, 9, 10, 16, 17], [11, 12, 13, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 34932⟩⟩, [6, 7, 8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨85, 0⟩], ⟨67128, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 204⟩, ⟨51, 0⟩, ⟨0, 255⟩], ⟨0, 341112⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 204⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨0, 36300⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨2585, 0⟩, ⟨0, 0⟩, ⟨2679, 0⟩, ⟨2475, 0⟩], ⟨5229804, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 45⟩], ⟨0, 125516⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 35608⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨11, 0⟩], ⟨1572, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 33564⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 57⟩, ⟨0, 55⟩], ⟨0, 113112⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 85⟩], ⟨0, 67128⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 2585⟩, ⟨0, 0⟩, ⟨0, 2679⟩, ⟨0, 2475⟩], ⟨0, 5229804⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 13, 13, 10, 10, 10, 11, 11, 11, 11, 11, 11], [13, 13, 10, 10, 10, 11, 11, 11, 11, 11, 11], [14, 10, 10, 10, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11], [15, 16, 17, 17, 17, 17, 17, 17], [16, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17], [18, 19, 19, 20, 20], [19, 19, 20, 20], [21, 10, 10], [10, 10], [22], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨13, by decide⟩],
    14134774938542650960768680480728876296388284319550317089887502224406347776⟩,
  ⟨⟨⟨![7478, 8772, 9244, 9622, 11684], 13⟩, [⟨![456, 676, 784, 784, 900], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 3, 7, 8], ![0, 1, 3, 5, 8], ![0, 9, 3, 4, 6], ![0, 9, 3, 7, 6], ![0, 9, 10, 4, 6], ![0, 9, 3, 7, 8], ![0, 9, 3, 5, 8], ![0, 9, 11, 5, 8], ![0, 12, 1, 2, 5], ![0, 12, 1, 5, 8], ![0, 12, 11, 5, 8]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 1824⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨34932, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨55, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨37636, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 102768⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 27⟩], ⟨0, 55432⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨2704, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 47⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 32228⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨34, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩], ⟨74368, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 34⟩], ⟨0, 51384⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17432⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨79512, 0⟩⟩, [6, 7, 8], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 441⟩, ⟨0, 423⟩, ⟨0, 457⟩, ⟨0, 423⟩], ⟨0, 1176964⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 441⟩, ⟨0, 0⟩, ⟨0, 457⟩, ⟨0, 423⟩], ⟨0, 891016⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨54, 0⟩], ⟨43120, 0⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨38092, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 110408⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5], [6, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5], [7, 3, 3, 3, 4, 4, 4, 5, 5, 5], [3, 3, 3, 4, 4, 4, 5, 5, 5], [8, 9, 10, 10, 10, 11, 11, 11], [9, 10, 10, 10, 11, 11, 11], [10, 10, 10, 11, 11, 11], [12, 13, 14, 14, 14], [13, 14, 14, 14], [14, 14, 14], [15, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨14, by decide⟩],
    14134774938542650960768680480728876296388284319550317385034281503852331008⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0245_fast : w150D5Packet0245.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0245_checked : w150D5Packet0245.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0245_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0245_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0245) 96745881600000000 565128192 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0246 : List (ChamberPacket 4) := [
  ⟨⟨⟨![10044, 12132, 12906, 13410, 16308], 18⟩, [⟨![456, 672, 786, 786, 900], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![456, 672, 774, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![456, 676, 778, 778, 912], 1⟩, ⟨![456, 672, 780, 780, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![456, 676, 784, 784, 900], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 3], ![0, 1, 6, 7, 3], ![0, 1, 7, 3, 4], ![0, 1, 7, 8, 4], ![0, 1, 7, 8, 9], ![0, 10, 1, 2, 5], ![0, 10, 1, 6, 2], ![0, 10, 11, 1, 5], ![0, 10, 11, 12, 5], ![0, 10, 11, 13, 1], ![0, 10, 14, 2, 5], ![0, 10, 14, 12, 5], ![0, 11, 1, 5, 4], ![0, 11, 1, 8, 4], ![0, 11, 15, 8, 4], ![0, 11, 15, 16, 4], ![0, 11, 12, 5, 4], ![0, 11, 12, 16, 4], ![0, 11, 1, 8, 9], ![0, 11, 13, 1, 9], ![0, 11, 13, 17, 9], ![0, 11, 15, 8, 9], ![0, 11, 15, 17, 9]], [
      ⟨⟨![⟨3025, 0⟩, ⟨10780, 0⟩, ⟨2695, 0⟩, ⟨3307, 0⟩], ⟨13341132, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 105252⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [0, 1], [4, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4716, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨143784, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨46356, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [11, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 33816⟩⟩, [2, 3, 7, 8, 9, 10, 11, 12, 13], [4, 5, 6, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 2805⟩, ⟨49, 0⟩, ⟨0, 49⟩], ⟨0, 1859880⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 918⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨0, 608688⟩⟩, [4], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 33816⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨0, 68⟩, ⟨0, 17⟩, ⟨0, 119⟩], ⟨0, 185424⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩], ⟨46356, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨9432, 0⟩⟩, [7, 8], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 38532⟩⟩, [7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨147, 0⟩, ⟨148, 0⟩, ⟨131, 0⟩, ⟨165, 0⟩], ⟨399144, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨46356, 0⟩⟩, [9, 10, 20], [11, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩, ⟨108, 0⟩], ⟨123420, 0⟩⟩, [9, 10], [12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨113988, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨129636, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 2915⟩, ⟨98, 0⟩, ⟨0, 0⟩], ⟨0, 1831692⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 110⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨32904, 0⟩⟩, [14, 15, 18], [16, 17, 19]⟩,
      ⟨⟨![⟨2695, 0⟩, ⟨2695, 0⟩, ⟨2401, 0⟩, ⟨3025, 0⟩], ⟨7304796, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨105252, 0⟩⟩, [14, 15, 16, 17, 18, 19], [20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨2585, 0⟩, ⟨2915, 0⟩, ⟨2303, 0⟩, ⟨2915, 0⟩], ⟨7238988, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨34500, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 34⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨12084, 0⟩⟩, [20, 21], [22, 23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 2016⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨17, 0⟩, ⟨119, 0⟩, ⟨17, 0⟩], ⟨151152, 0⟩⟩, [23], [24]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [6, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [8, 9, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [10, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [11, 12, 12, 5, 13, 13, 14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [12, 12, 5, 13, 13, 14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [15, 16, 17, 17, 14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [16, 17, 17, 14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [18, 18, 14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [19, 14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [20, 21, 21, 22, 22, 23, 23, 23, 23, 23], [21, 21, 22, 22, 23, 23, 23, 23, 23], [24, 25, 25, 23, 23, 23, 23, 23], [25, 25, 23, 23, 23, 23, 23], [21, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23], [16, 16, 26, 26], [26, 27, 27], [27, 27], [28], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨9, by decide⟩],
    14134774938542650960768680480728527847244557278563730889436271373203800064⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0246_fast : w150D5Packet0246.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0246_checked : w150D5Packet0246.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0246_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0246_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0246) 96745881600000000 166201344 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0247 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9318, 12128, 12674, 13358, 17322], 18⟩, [⟨![456, 676, 676, 786, 1006], 1⟩, ⟨![456, 676, 676, 778, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩, ⟨![456, 672, 729, 729, 1014], 1⟩, ⟨![456, 676, 727, 727, 1014], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![456, 672, 676, 786, 1010], 1⟩, ⟨![456, 672, 780, 780, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![456, 672, 774, 786, 912], 1⟩, ⟨![456, 676, 778, 778, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 7, 2, 4], ![0, 1, 7, 6, 4], ![0, 8, 2, 3, 4], ![0, 8, 9, 3, 4], ![0, 8, 9, 10, 4], ![0, 11, 5, 3, 4], ![0, 11, 5, 6, 4], ![0, 11, 9, 3, 4], ![0, 11, 9, 10, 4], ![0, 11, 12, 6, 4], ![0, 11, 12, 10, 4], ![0, 11, 12, 9, 10], ![0, 11, 12, 13, 9], ![0, 11, 12, 14, 13], ![0, 15, 7, 2, 4], ![0, 15, 7, 6, 4], ![0, 15, 8, 2, 4], ![0, 15, 8, 10, 4], ![0, 15, 12, 6, 4], ![0, 15, 12, 10, 4], ![0, 15, 8, 9, 10], ![0, 15, 16, 17, 13], ![0, 15, 16, 14, 13], ![0, 15, 17, 8, 9], ![0, 15, 17, 13, 9], ![0, 15, 12, 9, 10], ![0, 15, 12, 13, 9], ![0, 15, 12, 14, 13]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 35388⟩⟩, [0, 3, 17], [1, 2, 4, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [0, 5, 6, 7], [3, 4, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨134118, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [0, 1, 2, 3, 4], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩], ⟨142230, 0⟩⟩, [0, 1, 2, 3, 4], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2594, 0⟩⟩, [0, 1, 2, 3, 4], [23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34020, 0⟩⟩, [1, 8], [2, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨53, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨39444, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 2601⟩, ⟨204, 0⟩, ⟨204, 0⟩], ⟨0, 1409868⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨243156, 0⟩⟩, [5, 6, 7], [23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨2907, 0⟩, ⟨102, 0⟩], ⟨2139336, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨98730, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨57, 0⟩, ⟨53, 0⟩], ⟨105270, 0⟩⟩, [8, 9], [12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1918, 0⟩⟩, [8, 9], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨36960, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨36960, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16], [23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨2805, 0⟩, ⟨102, 0⟩], ⟨2000520, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨54, 0⟩, ⟨1, 0⟩], ⟨37290, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨173292, 0⟩⟩, [10, 11], [14, 15, 16]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨52, 0⟩], ⟨67980, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨104, 0⟩], ⟨110880, 0⟩⟩, [12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨1378, 0⟩, ⟨0, 0⟩, ⟨153, 0⟩, ⟨2652, 0⟩], ⟨2816268, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩, ⟨1768, 0⟩], ⟨1482768, 0⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨52, 0⟩], ⟨42900, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨55, 0⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨172920, 0⟩⟩, [17, 18, 21], [19, 20, 22]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 2695⟩, ⟨16, 0⟩, ⟨204, 0⟩], ⟨0, 1600500⟩⟩, [17, 18, 19], [20, 21, 22]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨147840, 0⟩⟩, [17, 18, 19, 20, 21, 22], [23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1375⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨0, 886710⟩⟩, [19, 20], [21, 22]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨204, 0⟩, ⟨204, 0⟩, ⟨2601, 0⟩], ⟨2370354, 0⟩⟩, [23], [24, 25]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨179612, 0⟩⟩, [23], [26, 27]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 34932⟩⟩, [23], [28, 29, 30]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 34036⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 42790⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 98⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 110862⟩⟩, [24, 25], [28, 29, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2703⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨0, 1741648⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 2499⟩, ⟨0, 8⟩, ⟨0, 102⟩], ⟨0, 1821416⟩⟩, [26, 27], [28, 29, 30]⟩,
      ⟨⟨![⟨2758, 0⟩, ⟨2805, 0⟩, ⟨408, 0⟩, ⟨5202, 0⟩], ⟨7518408, 0⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨935, 0⟩, ⟨136, 0⟩, ⟨1734, 0⟩], ⟨2127504, 0⟩⟩, [28], [30]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨2695, 0⟩, ⟨392, 0⟩, ⟨4998, 0⟩], ⟨6065400, 0⟩⟩, [29], [30]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [0, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [6, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [17, 18, 18, 19, 19, 19, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [18, 18, 19, 19, 19, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [20, 21, 21, 21, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [21, 21, 21, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [22, 23, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [24, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [0, 25, 25, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27], [25, 25, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27], [26, 28, 28, 27, 27, 27, 27, 27, 27, 27, 27], [28, 28, 27, 27, 27, 27, 27, 27, 27, 27], [25, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27], [29, 29, 30, 30, 31, 31, 31], [32, 33, 33, 34, 34, 34], [33, 33, 34, 34, 34], [35, 36, 36, 36], [36, 36, 36], [37, 38], [39], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨4, by decide⟩],
    14134774938542650960768680480728353622672693758070437641637266307879534592⟩,
  ⟨⟨⟨![4876, 5384, 5412, 5420, 7708], 8⟩, [⟨![660, 672, 676, 676, 916], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨104544, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨70272, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35136, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨8, by decide⟩],
    14134774938542650960768680480728353622672693758070437660065995983079604224⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0247_fast : w150D5Packet0247.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0247_checked : w150D5Packet0247.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0247_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0247_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0247) 96745881600000000 1122643968 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0248 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4866, 6736, 6868, 7084, 10446], 10⟩, [⟨![456, 676, 676, 778, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 678, 678, 1116], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![456, 676, 727, 727, 1014], 1⟩, ⟨![456, 672, 729, 729, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 6, 5], ![0, 7, 8, 4, 5], ![0, 7, 1, 2, 4], ![0, 7, 1, 4, 5], ![0, 9, 3, 4, 5], ![0, 9, 3, 6, 5], ![0, 9, 8, 4, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 29304⟩⟩, [0, 4], [1, 2, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 30216⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 100⟩, ⟨2, 0⟩], ⟨0, 98256⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨30216, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 34272⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34020⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨52, 0⟩, ⟨1, 0⟩], ⟨36606, 0⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2], [1, 1, 1, 2, 2, 2], [4, 4, 5, 5, 5], [0, 5, 5, 5], [5, 5, 5], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨17, by decide⟩],
    14134774938542650960768680480728266510386761997823791017737763775217401856⟩,
  ⟨⟨⟨![4064, 5384, 5412, 5420, 8520], 8⟩, [⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 678, 678, 1116], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 4, 7], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩], ⟨108396, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 53⟩], ⟨0, 5172⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 74124⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨21, by decide⟩],
    14134774938542650960768680480728266510386761997823791036166493450417471488⟩,
  ⟨⟨⟨![2284, 3364, 3382, 3386, 5584], 5⟩, [⟨![456, 672, 676, 676, 1120], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 678, 678, 1116], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨22, by decide⟩],
    14134774938542650960768680480728222954243796117700467723640281431782981632⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0248_fast : w150D5Packet0248.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0248_checked : w150D5Packet0248.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0248_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0248_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0248) 96745881600000000 216053760 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0249 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7148, 8088, 8368, 9670, 9926], 12⟩, [⟨![660, 676, 676, 794, 794], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 2, 4, 6], ![0, 7, 2, 4, 6], ![0, 7, 8, 2, 6], ![0, 7, 8, 9, 6], ![0, 10, 1, 2, 5], ![0, 10, 1, 2, 6], ![0, 10, 11, 1, 6], ![0, 10, 11, 9, 6], ![0, 10, 8, 2, 6], ![0, 10, 8, 9, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨38532, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 2797⟩, ⟨0, 102⟩, ⟨0, 94⟩], ⟨0, 2029080⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 30216⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 31974⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 18⟩], ⟨0, 19056⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨558, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 18⟩], ⟨0, 25140⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 2569⟩, ⟨0, 94⟩, ⟨0, 188⟩], ⟨0, 1938900⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 95720⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 29100⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨0, 440⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9], [8, 8, 9, 9], [9, 10, 10], [10, 10], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨8, by decide⟩],
    14134774938542650960768657096702679001941593060592918071495466213208752128⟩,
  ⟨⟨⟨![5122, 6736, 7200, 8190, 8752], 10⟩, [⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 1, 6, 7, 5], ![0, 1, 7, 4, 5], ![0, 8, 2, 3, 4], ![0, 8, 2, 4, 5], ![0, 8, 2, 5, 9], ![0, 1, 8, 3, 4]], [
      ⟨⟨![⟨0, 110⟩, ⟨0, 3135⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 2163132⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 3135⟩, ⟨4, 0⟩, ⟨0, 106⟩], ⟨0, 2249592⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 145576⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨53, 0⟩], ⟨108396, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨34036, 0⟩⟩, [0, 1, 2, 3, 4], [8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 53⟩], ⟨0, 109968⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨35608, 0⟩⟩, [2, 3], [4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨55, 0⟩], ⟨73008, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨53, 0⟩], ⟨71436, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1352⟩⟩, [5, 6, 7], [8]⟩]⟩,
    [[0, 1, 1, 2, 3, 3, 3, 4], [1, 1, 2, 3, 3, 3, 4], [5, 6, 3, 3, 3, 4], [6, 3, 3, 3, 4], [3, 3, 3, 4], [7, 8, 9], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨17, by decide⟩],
    14134774938542650960768657096702679001941593060592993629359187729485660160⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0249_fast : w150D5Packet0249.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0249_checked : w150D5Packet0249.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0249_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0249_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0249) 96745881600000000 1048952832 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0250 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4788, 6736, 7420, 8414, 8642], 10⟩, [⟨![456, 672, 676, 898, 898], 1⟩, ⟨![456, 676, 786, 841, 841], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 672, 786, 843, 843], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 8, 6], ![0, 5, 3, 4, 8], ![0, 5, 2, 3, 4], ![0, 9, 5, 4, 8], ![0, 9, 5, 2, 4], ![0, 9, 1, 2, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 3820⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 35608⟩⟩, [0], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨57, 0⟩, ⟨0, 0⟩], ⟨13452, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨112, 0⟩, ⟨110, 0⟩], ⟨211452, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨56, 0⟩, ⟨55, 0⟩], ⟨87246, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨57, 0⟩, ⟨114, 0⟩, ⟨114, 0⟩], ⟨218652, 0⟩⟩, [2, 3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨57, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨44160, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨57, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨43248, 0⟩⟩, [5, 6], [7]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1], [2, 2, 3, 4, 4, 4], [3, 5, 4, 4, 4], [5, 4, 4, 4], [4, 4, 4], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨25, by decide⟩],
    14134774938542650960768657096702679001941593060592974739893273843090849792⟩,
  ⟨⟨⟨![4430, 6072, 6410, 7400, 8088], 9⟩, [⟨![456, 676, 676, 892, 900], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 4, 6], ![0, 7, 5, 2, 4], ![0, 7, 5, 4, 6], ![0, 7, 8, 4, 6]], [
      ⟨⟨![⟨2, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨39444, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 53⟩, ⟨0, 55⟩], ⟨0, 109056⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨38092, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 110408⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨31, by decide⟩],
    14134774938542650960768657096702679001941593060592993924505967008931643392⟩,
  ⟨⟨⟨![5880, 8088, 8520, 9840, 10872], 12⟩, [⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 676, 676, 880, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![456, 672, 774, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![456, 676, 676, 892, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 4], ![0, 7, 1, 5, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 6, 4], ![0, 7, 10, 9, 4], ![0, 7, 1, 2, 5], ![0, 7, 11, 2, 5], ![0, 7, 11, 8, 5]], [
      ⟨⟨![⟨55, 0⟩, ⟨196, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨233820, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 30012⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨143784, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4716, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 2695⟩, ⟨0, 98⟩, ⟨0, 0⟩], ⟨0, 1938228⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2915, 0⟩, ⟨2915, 0⟩, ⟨2597, 0⟩, ⟨2585, 0⟩], ⟨7361172, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 110⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨32904, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨38532, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 34044⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨135036, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨212, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩], ⟨245232, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨129636, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [9, 7, 7, 7], [7, 7, 7], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨11, by decide⟩],
    14134774938542650960768657096702330552797866019606407428907956878283112448⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0250_fast : w150D5Packet0250.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0250_checked : w150D5Packet0250.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0250_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0250_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0250) 96745881600000000 441047040 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0251 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3840, 5392, 5600, 6480, 7488], 8⟩, [⟨![456, 676, 676, 786, 1006], 1⟩, ⟨![456, 672, 676, 786, 1010], 1⟩, ⟨![456, 672, 774, 786, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![456, 676, 676, 880, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨36960, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨35388, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨34036, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨15, by decide⟩],
    14134774938542650960768657096702156328226002499113114181108951812958846976⟩,
  ⟨⟨⟨![4784, 6744, 8008, 8120, 8344], 10⟩, [⟨![456, 672, 824, 824, 824], 1⟩, ⟨![1368, 2028, 2468, 2468, 2468], 3⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 676, 786, 841, 841], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![456, 672, 786, 843, 843], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 14416⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 57⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 44160⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 57⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 44160⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨19, by decide⟩],
    14134774938542650176130940173367583522467915159634672727098843285086535680⟩,
  ⟨⟨⟨![6302, 6979, 7404, 7600, 7715], 10⟩, [⟨![660, 735, 735, 735, 735], 1⟩, ⟨![1980, 2028, 2264, 2264, 2264], 3⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 739, 739, 786], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 718, 718, 718, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 59⟩, ⟨0, 8⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 131550⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 16⟩, ⟨0, 118⟩, ⟨0, 118⟩], ⟨0, 226800⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 16⟩, ⟨0, 110⟩, ⟨0, 126⟩], ⟨0, 226800⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨23, by decide⟩],
    14134774885886505126490087131770559352840522237124106665803724242741624832⟩,
  ⟨⟨⟨![4982, 5576, 5781, 5977, 6484], 8⟩, [⟨![660, 718, 718, 718, 786], 1⟩, ⟨![660, 676, 739, 739, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 7, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 21⟩, ⟨13, 0⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 19604⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨36300, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 39⟩, ⟨55, 0⟩, ⟨8, 0⟩], ⟨58812, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨2, by decide⟩],
    14134774885886505126490087131769862454553068155150933674607703981444562944⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0251_fast : w150D5Packet0251.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0251_checked : w150D5Packet0251.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0251_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0251_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0251) 96745881600000000 4376306176 = true := by decide +kernel

end Goldbach.DS7.Finite

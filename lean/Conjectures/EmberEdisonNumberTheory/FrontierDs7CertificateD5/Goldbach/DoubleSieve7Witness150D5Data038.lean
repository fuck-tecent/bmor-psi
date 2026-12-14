import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data022

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data038 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0271 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6636, 6736, 6778, 6814, 9036], 10⟩, [⟨![660, 676, 676, 688, 900], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 9, 5, 3, 4], ![0, 9, 5, 6, 4], ![0, 9, 8, 6, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [0, 4], [1, 2, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨12, 0⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩], ⟨6756, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 12⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 2016⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩], ⟨6096, 0⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2], [1, 1, 1, 2, 2, 2], [4, 4, 5, 5, 5], [0, 5, 5, 5], [5, 5, 5], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨19, by decide⟩],
    7067386679429113642435490477756853783934621691061255056949846568033320960⟩,
  ⟨⟨⟨![5332, 5384, 5412, 5420, 7252], 8⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6744, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨4728, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨4728, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨23, by decide⟩],
    7067386679429113642435490477756853783934621691061255075378576243233390592⟩,
  ⟨⟨⟨![3304, 3364, 3382, 3386, 4564], 5⟩, [⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨24, by decide⟩],
    7067386679429113642435490477756679559362758170567961827579571177909125120⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0271_fast : w150D5Packet0271.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0271_checked : w150D5Packet0271.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0271_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0271_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0271) 96745881600000000 534528 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0272 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7992, 8088, 8160, 9456, 9504], 12⟩, [⟨![660, 676, 676, 794, 794], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩, ⟨![672, 672, 676, 790, 790], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![672, 676, 676, 788, 788], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 8, 5, 4], ![0, 1, 8, 4, 6], ![0, 9, 3, 4, 6], ![0, 9, 3, 7, 6], ![0, 9, 10, 7, 6], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 9, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2248⟩⟩, [0, 9], [1, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 6⟩], ⟨0, 9432⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 558⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨3702, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 12⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨0, 2640⟩⟩, [2, 6], [3, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨440, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨0, 2334⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [1, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [5, 7, 8, 8, 8], [7, 8, 8, 8], [8, 8, 8], [0, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨36, by decide⟩],
    7067386679429113642435467093731004938631657473090442239009041408038273024⟩,
  ⟨⟨⟨![10656, 11021, 11621, 12031, 12271], 16⟩, [⟨![660, 735, 735, 735, 735], 1⟩, ⟨![672, 732, 732, 732, 732], 1⟩, ⟨![2016, 2028, 2252, 2252, 2252], 3⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 714, 714, 714, 786], 1⟩, ⟨![1980, 2028, 2264, 2264, 2264], 3⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 739, 739, 786], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 718, 718, 718, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 57⟩, ⟨0, 4⟩, ⟨0, 112⟩, ⟨0, 112⟩], ⟨0, 205200⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 12⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 47760⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 22680⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 4⟩, ⟨0, 110⟩, ⟨0, 114⟩], ⟨0, 205200⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 12⟩, ⟨0, 18⟩, ⟨0, 18⟩], ⟨0, 78180⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 8⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 131550⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 24⟩], ⟨0, 78180⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 6⟩], ⟨0, 22680⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5070, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 12540⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨8, 0⟩, ⟨55, 0⟩, ⟨63, 0⟩], ⟨131550, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨48, by decide⟩],
    7067386626772967808156897128798885289530586649621630833317299437571145728⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0272_fast : w150D5Packet0272.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0272_checked : w150D5Packet0272.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0272_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0272_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0272) 96745881600000000 253287168 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0273 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7992, 8212, 8372, 8782, 9842], 12⟩, [⟨![660, 718, 718, 718, 786], 1⟩, ⟨![660, 676, 739, 739, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![672, 714, 714, 714, 786], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 4, 6], ![0, 1, 5, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 3, 4], ![0, 10, 9, 4, 6], ![0, 10, 9, 11, 6], ![0, 10, 5, 4, 6], ![0, 10, 5, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 8, 3, 4]], [
      ⟨⟨![⟨0, 59⟩, ⟨0, 6⟩, ⟨0, 12⟩, ⟨0, 0⟩], ⟨0, 51864⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6056, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨13, 0⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 19604⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨51864, 0⟩⟩, [1, 8], [2, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 57⟩, ⟨0, 0⟩], ⟨0, 5628⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 17508⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 51⟩, ⟨55, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 80⟩, ⟨39, 0⟩, ⟨0, 55⟩, ⟨0, 8⟩], ⟨0, 70032⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 39⟩, ⟨55, 0⟩, ⟨8, 0⟩], ⟨58812, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨17508, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨660, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9], [8, 8, 9, 9], [3, 10, 10], [10, 10], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨60, by decide⟩],
    7067386626772967808156897128798188391243132567648457842121279176274083840⟩,
  ⟨⟨⟨![7992, 8132, 8172, 8822, 10082], 12⟩, [⟨![660, 676, 676, 786, 802], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 6, 3, 4, 7], ![0, 6, 3, 8, 7], ![0, 6, 9, 8, 7], ![0, 10, 3, 4, 7], ![0, 10, 3, 8, 7], ![0, 10, 11, 4, 7], ![0, 10, 11, 5, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [0, 10], [1, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 74580⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 43752⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨3396, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 212⟩, ⟨117, 0⟩, ⟨0, 141⟩, ⟨0, 24⟩], ⟨0, 175008⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 212⟩, ⟨0, 165⟩, ⟨0, 141⟩, ⟨0, 24⟩], ⟨0, 365640⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩], ⟨111540, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 8⟩], ⟨0, 53808⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩, ⟨8, 0⟩], ⟨42588, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨13452, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨39696, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨660, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [7, 8, 8, 9, 9], [8, 8, 9, 9], [10, 11, 11], [11, 11], [0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨72, by decide⟩],
    7067386626772967808156897128798188391243132572600217999262800275803471872⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0273_fast : w150D5Packet0273.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0273_checked : w150D5Packet0273.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0273_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0273_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0273) 96745881600000000 331038720 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0274 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5328, 5418, 5448, 5468, 7138], 8⟩, [⟨![672, 676, 678, 678, 896], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨7, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨12828, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 12828⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨76, by decide⟩],
    7067386626772967808156897128798188391243132572600293557126521792080379904⟩,
  ⟨⟨⟨![6648, 6774, 6790, 6822, 8966], 10⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![672, 676, 678, 678, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 680, 680, 680, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨1344, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3372⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 6744⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3372⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5400⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨82, by decide⟩],
    7067386626772967808156897128798188391243132572600293852273301071526363136⟩,
  ⟨⟨⟨![3312, 3384, 3390, 3402, 4512], 5⟩, [⟨![660, 676, 676, 676, 912], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 680, 680, 680, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨83, by decide⟩],
    7067386626772967808156897128797839942099405531613707356675290940877832192⟩,
  ⟨⟨⟨![5328, 5418, 5438, 6298, 6318], 8⟩, [⟨![660, 676, 676, 794, 794], 1⟩, ⟨![672, 676, 676, 788, 788], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3702⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5730⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 6⟩], ⟨0, 11460⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨87, by decide⟩],
    7067386626772967808156873744771991096796441313642894538734485780882784256⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0274_fast : w150D5Packet0274.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0274_checked : w150D5Packet0274.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0274_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0274_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0274) 96745881600000000 1175040 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0275 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4721, 4725, 4727, 4731, 6296], 7⟩, [⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![675, 675, 675, 675, 900], 1⟩, ⟨![674, 674, 676, 676, 900], 1⟩, ⟨![2024, 2024, 2024, 2028, 2700], 3⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨88, by decide⟩],
    3533692549872346552544376090993950749264119258127854601378864077146685440⟩,
  ⟨⟨⟨![6061, 6065, 6071, 6079, 8124], 9⟩, [⟨![672, 672, 672, 672, 912], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![675, 675, 675, 675, 900], 1⟩, ⟨![674, 674, 676, 676, 900], 1⟩, ⟨![2024, 2024, 2024, 2028, 2700], 3⟩, ⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 672, 672, 676, 908], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 672⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 672⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨91, by decide⟩],
    3533692549872346552544376090993602300120392217141268105780853946498154496⟩,
  ⟨⟨⟨![5384, 5392, 5400, 5868, 6756], 8⟩, [⟨![676, 676, 676, 786, 786], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![672, 672, 672, 786, 798], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 53⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨94, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨95, by decide⟩],
    3533692549872346552544329322941556160370736740213131808883004616382349312⟩,
  ⟨⟨⟨![3364, 3368, 3376, 3404, 4488], 5⟩, [⟨![672, 672, 676, 680, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨96, by decide⟩],
    3533692549872346552544329322941556160370736740213207366746726132659257344⟩,
  ⟨⟨⟨![3364, 3372, 3376, 3396, 4492], 5⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨97, by decide⟩],
    3533692549872346552544329322941556160370736740213207661893505412105240576⟩,
  ⟨⟨⟨![5390, 5394, 5400, 5420, 7196], 8⟩, [⟨![674, 674, 676, 676, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![2024, 2024, 2024, 2028, 2700], 3⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨99, by decide⟩],
    3533692549872346552544329322941556160370736740213207680322235087305310208⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0275_fast : w150D5Packet0275.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0275_checked : w150D5Packet0275.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0275_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0275_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0275) 96745881600000000 668672 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0276 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6058, 6062, 6072, 6096, 8112], 9⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![674, 674, 676, 676, 900], 1⟩, ⟨![2024, 2024, 2024, 2028, 2700], 3⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 672, 676, 908], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2700⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨102, by decide⟩],
    3533692549872346552544329322941207711227009699226621184724224956656779264⟩,
  ⟨⟨⟨![4708, 4716, 4724, 5514, 5538], 7⟩, [⟨![672, 672, 672, 792, 792], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![672, 672, 672, 786, 798], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![672, 676, 676, 788, 788], 1⟩, ⟨![672, 672, 676, 790, 790], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨103, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨105, by decide⟩],
    3533692549872346552544305938915358865924045481255808348354690121461661696⟩,
  ⟨⟨⟨![8756, 8776, 9491, 9809, 9968], 13⟩, [⟨![672, 672, 752, 752, 752], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![676, 676, 731, 731, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 672, 735, 735, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![2028, 2028, 2248, 2248, 2248], 3⟩, ⟨![2016, 2028, 2252, 2252, 2252], 3⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 2, 3], ![0, 7, 1, 5, 3], ![0, 7, 8, 5, 3]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 36960⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨17120, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 36960⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨57, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩], ⟨14400, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨57, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨14400, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨106, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨109, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨111, by decide⟩],
    3533692549872344983268895476272062099710835015317940617348642662141394944⟩,
  ⟨⟨⟨![6060, 6072, 6279, 6597, 7392], 9⟩, [⟨![676, 676, 731, 731, 786], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 672, 735, 735, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 3], ![0, 7, 8, 6, 3]], [
      ⟨⟨![⟨0, 51⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 28848⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 28848⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 28848⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 28848⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨112, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨115, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨117, by decide⟩],
    3533692549872344983268895476271365201423380933344767626152622400844333056⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0276_fast : w150D5Packet0276.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0276_checked : w150D5Packet0276.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0276_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0276_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0276) 96745881600000000 17294336 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0277 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6728, 6744, 6784, 7334, 8410], 10⟩, [⟨![672, 676, 676, 786, 790], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 8, 2, 3], ![0, 7, 1, 2, 3], ![0, 7, 1, 6, 3], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨74580, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 111540⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨111540, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨37620, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨7, by decide⟩],
    3533692549872344983268895476271365201423380938296527783294143500373721088⟩,
  ⟨⟨⟨![5380, 5392, 5424, 5440, 7164], 8⟩, [⟨![672, 672, 676, 680, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 676, 678, 678, 896], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 6, 1, 2, 5], ![0, 7, 1, 4, 5], ![0, 7, 6, 1, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1352⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 676⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨12, by decide⟩],
    3533692549872344983268895476271365201423380938296603341157865016650629120⟩,
  ⟨⟨⟨![4036, 4048, 4060, 4068, 5388], 6⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![672, 676, 678, 678, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨676, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨14, by decide⟩],
    3533692549872344983268895476271365201423380938296603636304644296096612352⟩,
  ⟨⟨⟨![3366, 3370, 3382, 3386, 4496], 5⟩, [⟨![674, 674, 676, 676, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨15, by decide⟩],
    3533692549872344983268895476271365201423380938296603654733373971296681984⟩,
  ⟨⟨⟨![3362, 3366, 3382, 3386, 4504], 5⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![674, 674, 676, 676, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨16, by decide⟩],
    3533692549872344983268895476271016752279653897310017159135363840648151040⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0277_fast : w150D5Packet0277.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0277_checked : w150D5Packet0277.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0277_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0277_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0277) 96745881600000000 1984512 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0278 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4708, 4720, 4744, 5508, 5520], 7⟩, [⟨![672, 676, 676, 788, 788], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![672, 672, 676, 790, 790], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2248⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨19, by decide⟩],
    3533692549872344983268872092245167906976689679339204322765829005453033472⟩,
  ⟨⟨⟨![11460, 11753, 12313, 12637, 13037], 17⟩, [⟨![672, 732, 732, 732, 732], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 714, 714, 714, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![2028, 2138, 2138, 2138, 2358], 3⟩, ⟨![676, 676, 731, 731, 786], 1⟩, ⟨![2028, 2028, 2248, 2248, 2248], 3⟩, ⟨![2016, 2028, 2252, 2252, 2252], 3⟩, ⟨![676, 731, 731, 731, 731], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 8, 9, 5, 4], ![0, 8, 1, 5, 4], ![0, 8, 1, 7, 4], ![0, 10, 1, 6, 7], ![0, 10, 8, 1, 7]], [
      ⟨⟨![⟨57, 0⟩, ⟨4, 0⟩, ⟨110, 0⟩, ⟨114, 0⟩], ⟨205200, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨36960, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨1, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨60540, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨23880, 0⟩⟩, [0, 1, 2, 3], [7, 8]⟩,
      ⟨⟨![⟨551, 0⟩, ⟨2, 0⟩, ⟨74, 0⟩, ⟨38, 0⟩], ⟨453720, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨686, 0⟩, ⟨0, 3⟩, ⟨0, 84⟩, ⟨0, 84⟩], ⟨335820, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨10140, 0⟩⟩, [4, 5, 6], [7, 8]⟩,
      ⟨⟨![⟨686, 0⟩, ⟨0, 3⟩, ⟨0, 56⟩, ⟨0, 112⟩], ⟨335820, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3], [1, 1, 2, 2, 2, 3, 3], [4, 2, 2, 2, 3, 3], [2, 2, 2, 3, 3], [5, 5, 6, 6], [7, 6, 6], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨28, by decide⟩],
    3533692497216199148990302127313048257875618855870392917074087034985906176⟩,
  ⟨⟨⟨![8088, 8264, 8384, 8708, 9756], 12⟩, [⟨![2028, 2138, 2138, 2138, 2358], 3⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![676, 676, 731, 731, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 714, 714, 714, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 9, 5, 3, 4], ![0, 9, 5, 6, 4], ![0, 9, 8, 6, 4]], [
      ⟨⟨![⟨0, 52⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨0, 30876⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨676, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨0, 30876⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 51⟩, ⟨55, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨30200, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 32904⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 30200⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 51⟩, ⟨57, 0⟩, ⟨0, 0⟩], ⟨5628, 0⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2], [1, 1, 1, 2, 2, 2], [4, 4, 5, 5, 5], [6, 5, 5, 5], [5, 5, 5], [3, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨37, by decide⟩],
    3533692497216199148990302127312351359588164773897219925878066773688844288⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0278_fast : w150D5Packet0278.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0278_checked : w150D5Packet0278.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0278_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0278_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0278) 96745881600000000 174757632 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0279 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5384, 5412, 5420, 5858, 6726], 8⟩, [⟨![672, 676, 676, 786, 790], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨111540, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨74580, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨41, by decide⟩],
    3533692497216199148990302127312351359588164778848980083019587873218232320⟩,
  ⟨⟨⟨![3364, 3382, 3388, 3392, 4474], 5⟩, [⟨![672, 676, 678, 678, 896], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨42, by decide⟩],
    3533692497216199148990302127312351359588164778849055640883309389495140352⟩,
  ⟨⟨⟨![3364, 3382, 3384, 3388, 4482], 5⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![672, 676, 678, 678, 896], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨43, by decide⟩],
    3533692497216199148990302127312351359588164778849055936030088668941123584⟩,
  ⟨⟨⟨![3364, 3382, 3386, 3932, 3936], 5⟩, [⟨![672, 676, 676, 788, 788], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨44, by decide⟩],
    3533692497216199148990278743286154065141473519891656622491273378297544704⟩,
  ⟨⟨⟨![8211, 8376, 8651, 8761, 9201], 12⟩, [⟨![720, 720, 720, 720, 720], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![1407, 1407, 1407, 1407, 1572], 2⟩, ⟨![2028, 2138, 2138, 2138, 2358], 3⟩, ⟨![676, 676, 731, 731, 786], 1⟩, ⟨![676, 731, 731, 731, 731], 1⟩, ⟨![2028, 2028, 2248, 2248, 2248], 3⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨47, by decide⟩],
    1766845432437814819407004626570129742048134958994773958952480833693286400⟩,
  ⟨⟨⟨![5463, 5573, 5628, 5738, 6398], 8⟩, [⟨![676, 676, 676, 676, 896], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![1407, 1407, 1407, 1407, 1572], 2⟩, ⟨![2028, 2138, 2138, 2138, 2358], 3⟩, ⟨![676, 676, 731, 731, 786], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨48, by decide⟩],
    1766845432437814819407004626569432843760680877021600967756460572396224512⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0279_fast : w150D5Packet0279.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0279_checked : w150D5Packet0279.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0279_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0279_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0279) 96745881600000000 468846848 = true := by decide +kernel

end Goldbach.DS7.Finite

import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data021
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data022

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data037 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0252 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5548, 6210, 6352, 6784, 7506], 9⟩, [⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 3], ![0, 7, 2, 3, 4], ![0, 7, 2, 4, 5], ![0, 7, 8, 2, 5]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨36300, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 105252⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩], ⟨111540, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩, ⟨8, 0⟩], ⟨42588, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨8, by decide⟩],
    14134774885886505126490087131769862454553068160102693831749225080973950976⟩,
  ⟨⟨⟨![4684, 5526, 5770, 5896, 6924], 8⟩, [⟨![456, 676, 786, 786, 896], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 2, 7]], [
      ⟨⟨![⟨47, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨170556, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨102, 0⟩, ⟨0, 47⟩, ⟨55, 0⟩], ⟨75240, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨55, 0⟩], ⟨6288, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨12, by decide⟩],
    14134774885886505126490087131769862454553068160102769389612946597250859008⟩,
  ⟨⟨⟨![7824, 9711, 10049, 10358, 12458], 14⟩, [⟨![456, 676, 784, 784, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![456, 729, 729, 786, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 680, 680, 680, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩, ⟨![456, 748, 748, 748, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 2, 3, 7, 4], ![0, 2, 3, 7, 8], ![0, 2, 7, 8, 9], ![0, 10, 7, 8, 9], ![0, 10, 11, 8, 9], ![0, 10, 11, 12, 9], ![0, 13, 5, 3, 4], ![0, 13, 5, 6, 3], ![0, 13, 3, 7, 4], ![0, 13, 3, 7, 8], ![0, 13, 10, 5, 4], ![0, 13, 10, 7, 4], ![0, 13, 10, 7, 8], ![0, 13, 10, 11, 8]], [
      ⟨⟨![⟨0, 53⟩, ⟨2, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 109056⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 9, 10], [3, 4, 5, 11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 79512⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 54⟩], ⟨0, 42444⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 109968⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨1824, 0⟩⟩, [3, 11], [4, 12]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 102⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 67128⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 102768⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨1, 0⟩, ⟨0, 28⟩, ⟨0, 27⟩], ⟨0, 54756⟩⟩, [3, 4, 5], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 34⟩], ⟨0, 51384⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 51⟩, ⟨0, 17⟩, ⟨0, 34⟩], ⟨0, 85860⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 53⟩, ⟨53, 0⟩], ⟨0, 25080⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 108⟩], ⟨0, 123420⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 34⟩, ⟨34, 0⟩, ⟨0, 102⟩], ⟨0, 67632⟩⟩, [9, 10], [15, 16]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 55⟩, ⟨0, 56⟩, ⟨0, 54⟩], ⟨0, 148044⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 51⟩], ⟨0, 90888⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨441, 0⟩, ⟨440, 0⟩, ⟨457, 0⟩, ⟨423, 0⟩], ⟨1188456, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨46356, 0⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 45444⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [11, 10, 10, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10, 10, 10], [12, 1, 1, 13, 13, 14, 14], [1, 1, 13, 13, 14, 14], [5, 15, 15, 16, 16], [15, 15, 16, 16], [17, 18, 18], [18, 18], [19], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨11, by decide⟩],
    14134774885886505126490087131769862454553068160102769684759725876696842240⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0252_fast : w150D5Packet0252.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0252_checked : w150D5Packet0252.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0252_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0252_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0252) 96745881600000000 10356678720 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0253 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7400, 9708, 10124, 10496, 12672], 14⟩, [⟨![456, 676, 784, 784, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![456, 723, 723, 786, 912], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![456, 729, 729, 786, 900], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![456, 676, 778, 778, 912], 1⟩, ⟨![456, 744, 744, 744, 912], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 680, 680, 680, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩, ⟨![456, 748, 748, 748, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 4], ![0, 7, 8, 9, 4], ![0, 10, 11, 12, 7], ![0, 13, 5, 3, 4], ![0, 13, 5, 6, 4], ![0, 13, 7, 3, 4], ![0, 13, 7, 9, 4], ![0, 13, 10, 5, 3], ![0, 13, 10, 7, 3], ![0, 13, 10, 11, 7]], [
      ⟨⟨![⟨53, 0⟩, ⟨59, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨137748, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 7⟩], ⟨0, 7404⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 79512⟩⟩, [0, 1, 2], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 54⟩], ⟨0, 42444⟩⟩, [0, 1, 2], [7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨59, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨135012, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 119⟩], ⟨0, 150948⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨46356, 0⟩⟩, [3, 4, 5, 9, 10], [6, 13]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨10, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩], ⟨24192, 0⟩⟩, [3, 4, 5], [7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨63, 0⟩, ⟨47, 0⟩, ⟨0, 47⟩], ⟨42588, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [6], [7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨893, 0⟩, ⟨1113, 0⟩, ⟨901, 0⟩, ⟨1325, 0⟩], ⟨2904780, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 25⟩], ⟨0, 55788⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 108⟩], ⟨0, 123420⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 34⟩, ⟨34, 0⟩, ⟨0, 102⟩], ⟨0, 67632⟩⟩, [7, 8], [13]⟩,
      ⟨⟨![⟨0, 378⟩, ⟨0, 357⟩, ⟨0, 289⟩, ⟨0, 425⟩], ⟨0, 973476⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩], ⟨46356, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 147⟩, ⟨0, 148⟩, ⟨0, 131⟩, ⟨0, 165⟩], ⟨0, 399144⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨46356, 0⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3], [5, 5, 6, 7, 7, 7, 7, 7, 7, 7], [8, 6, 7, 7, 7, 7, 7, 7, 7], [6, 7, 7, 7, 7, 7, 7, 7], [9, 9, 9, 9, 9, 9, 9], [10, 11, 11, 12, 12, 13], [11, 11, 12, 12, 13], [14, 15, 15, 6], [15, 15, 6], [16, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨8, by decide⟩],
    14134774885886505126490087131769514005409341119116183189161715746048311296⟩,
  ⟨⟨⟨![5416, 7585, 7832, 8233, 10534], 11⟩, [⟨![456, 676, 676, 786, 1006], 1⟩, ⟨![456, 676, 676, 778, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![456, 676, 727, 727, 1014], 1⟩, ⟨![456, 710, 710, 710, 1014], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![456, 723, 723, 786, 912], 1⟩, ⟨![456, 676, 778, 778, 912], 1⟩, ⟨![456, 744, 744, 744, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 8], ![0, 5, 9, 10, 8], ![0, 5, 9, 6, 8], ![0, 5, 2, 3, 4], ![0, 5, 9, 3, 4], ![0, 5, 9, 10, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2594, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩], ⟨142230, 0⟩⟩, [0], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 105252⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 8⟩, ⟨0, 102⟩], ⟨0, 147840⟩⟩, [1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨105252, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨110, 0⟩, ⟨118, 0⟩, ⟨102, 0⟩], ⟨259380, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨220, 0⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨259380, 0⟩⟩, [5], [6]⟩]⟩,
    [[0, 0, 0, 1, 1, 1], [2, 2, 3, 3, 3], [4, 3, 3, 3], [3, 3, 3], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨0, by decide⟩],
    14134774885886505126490087131769339780837477598622889941362710680724045824⟩,
  ⟨⟨⟨![2382, 3414, 3465, 3567, 5172], 5⟩, [⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![456, 676, 676, 778, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![456, 676, 727, 727, 1014], 1⟩, ⟨![456, 710, 710, 710, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨1, by decide⟩],
    14134774885886505126490087131769252668551545838376243317463208148061913088⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0253_fast : w150D5Packet0253.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0253_checked : w150D5Packet0253.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0253_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0253_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0253) 96745881600000000 7192074048 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0254 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4684, 5526, 5652, 6406, 6532], 8⟩, [⟨![660, 676, 676, 794, 794], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 6, 1, 2], ![0, 5, 6, 7, 1]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 31974⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 66450⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 132900⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨5, by decide⟩],
    14134774885886505126490063747743665160106376901145370371220910586053263360⟩,
  ⟨⟨⟨![2500, 3490, 3710, 4040, 4260], 5⟩, [⟨![456, 676, 786, 786, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨6, by decide⟩],
    14134774885886505126490063747743665160106376901145445929084632102330171392⟩,
  ⟨⟨⟨![2390, 3490, 3820, 4095, 4205], 5⟩, [⟨![456, 676, 786, 841, 841], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨7, by decide⟩],
    14134774885886505126490063747743665160106376901145427039618718215935361024⟩,
  ⟨⟨⟨![3864, 5571, 5787, 6504, 7074], 8⟩, [⟨![456, 676, 676, 892, 900], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![456, 729, 729, 786, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 53⟩, ⟨0, 55⟩], ⟨0, 109056⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 57⟩, ⟨0, 53⟩, ⟨0, 55⟩], ⟨0, 147588⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 147588⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨11, by decide⟩],
    14134774885886505126490063747743665160106376901145446224231411381776154624⟩,
  ⟨⟨⟨![3848, 5508, 5708, 6488, 7248], 8⟩, [⟨![456, 676, 676, 892, 900], 1⟩, ⟨![456, 676, 676, 880, 912], 1⟩, ⟨![456, 723, 723, 786, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![456, 729, 729, 786, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨53, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩], ⟨137748, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨41, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩], ⟨129636, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨129636, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨15, by decide⟩],
    14134774885886505126490063747743316710962649860158859728633401251127623680⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0254_fast : w150D5Packet0254.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0254_checked : w150D5Packet0254.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0254_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0254_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0254) 96745881600000000 11361148032 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0255 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2374, 3427, 3521, 4024, 4654], 5⟩, [⟨![456, 676, 676, 786, 1006], 1⟩, ⟨![456, 676, 676, 880, 912], 1⟩, ⟨![456, 723, 723, 786, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨16, by decide⟩],
    14134774885886505126490063747743142486390786339665566480834396185803358208⟩,
  ⟨⟨⟨![3302, 4842, 5612, 5667, 5777], 7⟩, [⟨![1368, 2028, 2468, 2468, 2468], 3⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![456, 676, 786, 841, 841], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨17, by decide⟩],
    14134774885886504341852346824408569680632699000187125026824287657931046912⟩,
  ⟨⟨⟨![3312, 3324, 3336, 3348, 4680], 5⟩, [⟨![660, 660, 660, 660, 960], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![660, 672, 672, 672, 924], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨18, by decide⟩],
    7067386784741410018819119019842463886555405448956810068065152749770113024⟩,
  ⟨⟨⟨![4694, 4698, 4700, 4728, 6380], 7⟩, [⟨![672, 672, 672, 676, 908], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![2012, 2012, 2012, 2028, 2736], 3⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨19, by decide⟩],
    7067386784741410018819025483737848933340503933620809473750899835411628032⟩,
  ⟨⟨⟨![7982, 8010, 8036, 8096, 11076], 12⟩, [⟨![660, 672, 672, 672, 924], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![2012, 2012, 2012, 2028, 2736], 3⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩, ⟨![660, 660, 660, 676, 944], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 6, 1, 2], ![0, 5, 6, 7, 2], ![0, 5, 7, 2, 4], ![0, 5, 7, 8, 4], ![0, 7, 2, 3, 4], ![0, 7, 9, 3, 4], ![0, 7, 9, 8, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 660⟩⟩, [0], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨5, 0⟩], ⟨1368, 0⟩⟩, [1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨3396, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨15, 0⟩], ⟨9480, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨6, 0⟩], ⟨3396, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨0, 660⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1], [2, 2, 3, 3, 4, 4, 4], [5, 6, 6, 4, 4, 4], [6, 6, 4, 4, 4], [7, 4, 4, 4], [4, 4, 4], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨28, by decide⟩],
    7067386784741410018819025483737674708768640413127516225951894770087362560⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0255_fast : w150D5Packet0255.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0255_checked : w150D5Packet0255.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0255_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0255_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0255) 96745881600000000 1523699968 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0256 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5304, 5328, 5352, 5952, 6864], 8⟩, [⟨![660, 660, 660, 786, 834], 1⟩, ⟨![660, 660, 660, 720, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![672, 672, 672, 786, 798], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨32, by decide⟩],
    7067386784741410018818978715685802793590848456692673176853050505295822848⟩,
  ⟨⟨⟨![3312, 3324, 3336, 3516, 4512], 5⟩, [⟨![660, 660, 660, 720, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨33, by decide⟩],
    7067386784741410018818978715685454344447121415706086681255040374647291904⟩,
  ⟨⟨⟨![3312, 3324, 3348, 3492, 4524], 5⟩, [⟨![660, 660, 672, 696, 912], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨34, by decide⟩],
    7067386784741410018818978715685454344447121415706162239118761890924199936⟩,
  ⟨⟨⟨![3312, 3336, 3348, 3468, 4536], 5⟩, [⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨35, by decide⟩],
    7067386784741410018818978715685454344447121415706162534265541170370183168⟩,
  ⟨⟨⟨![6674, 6690, 6704, 6828, 9104], 10⟩, [⟨![672, 672, 672, 676, 908], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![2012, 2012, 2012, 2028, 2736], 3⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7404⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨39, by decide⟩],
    7067386784741410018818978715685454344447121415706162552694270845570252800⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0256_fast : w150D5Packet0256.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0256_checked : w150D5Packet0256.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0256_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0256_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0256) 96745881600000000 15924224 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0257 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7310, 7338, 7364, 7496, 10092], 11⟩, [⟨![660, 660, 660, 676, 944], 1⟩, ⟨![2012, 2012, 2012, 2028, 2736], 3⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨45, by decide⟩],
    7067386784741410018818978715685280119875257895212869304895265780245987328⟩,
  ⟨⟨⟨![5304, 5328, 5352, 6348, 6468], 8⟩, [⟨![660, 660, 660, 810, 810], 1⟩, ⟨![660, 660, 660, 786, 834], 1⟩, ⟨![672, 672, 672, 786, 798], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![672, 672, 672, 792, 792], 1⟩, ⟨![660, 672, 672, 798, 798], 1⟩, ⟨![660, 660, 672, 804, 804], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2130, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨49, by decide⟩],
    7067386784741410018818955331659605499144157197735349716324736010375135232⟩,
  ⟨⟨⟨![4686, 4698, 4716, 4728, 6372], 7⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![668, 668, 676, 676, 912], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![672, 672, 672, 676, 908], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1344, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨52, by decide⟩],
    7067386784741406880268157790397467015445792329787601422573177603394371584⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0257_fast : w150D5Packet0257.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0257_checked : w150D5Packet0257.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0257_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0257_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0257) 96745881600000000 4833280 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0258 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7302, 7350, 7408, 7424, 10116], 11⟩, [⟨![660, 672, 672, 672, 924], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![668, 668, 676, 676, 912], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![660, 660, 676, 676, 928], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 2, 3, 4], ![0, 6, 2, 5, 3], ![0, 6, 7, 5, 3], ![0, 6, 7, 8, 3], ![0, 6, 8, 3, 4], ![0, 6, 8, 9, 4], ![0, 10, 1, 2, 4], ![0, 10, 6, 2, 4], ![0, 10, 6, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1344, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 660⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [0, 1], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨6, 0⟩], ⟨708, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨2, 0⟩], ⟨0, 3348⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [2, 3, 4, 5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 660⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 14100⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨5, 0⟩], ⟨1368, 0⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩], ⟨0, 1320⟩⟩, [9], [10]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [7, 8, 8, 6, 6, 6], [8, 8, 6, 6, 6], [9, 6, 6, 6], [6, 6, 6], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨63, by decide⟩],
    7067386784741406880268157790397292790873928809294308174774172538070106112⟩,
  ⟨⟨⟨![7968, 8016, 8088, 8892, 10236], 12⟩, [⟨![672, 672, 672, 786, 798], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 7, 3, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 5, 3], ![0, 10, 11, 7, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 7164⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨47268, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 7164⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨41892, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨2, 0⟩], ⟨27780, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 0, 0], [0, 0], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨8, by decide⟩],
    7067386784741406880268111022345420875696136852859465125675328273278566400⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0258_fast : w150D5Packet0258.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0258_checked : w150D5Packet0258.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0258_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0258_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0258) 96745881600000000 15240192 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0259 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5976, 6012, 6072, 6252, 8088], 9⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 2], ![0, 7, 1, 3, 4], ![0, 7, 1, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5412⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8100⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 6072⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨14, by decide⟩],
    7067386784741406880268111022345420875696136852859540683539049789555474432⟩,
  ⟨⟨⟨![5304, 5328, 5392, 5552, 7224], 8⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 12⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 12⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨18, by decide⟩],
    7067386784741406880268111022345072426552409811872954187941039658906943488⟩,
  ⟨⟨⟨![5304, 5352, 5392, 5504, 7248], 8⟩, [⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4044, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2016, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1356⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨22, by decide⟩],
    7067386784741406880268111022345072426552409811872954483087818938352926720⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0259_fast : w150D5Packet0259.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0259_checked : w150D5Packet0259.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0259_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0259_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0259) 96745881600000000 1658880 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0260 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7998, 8034, 8088, 8172, 10908], 12⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 672, 672, 676, 908], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩, ⟨![668, 668, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 11, 5, 3], ![0, 10, 11, 8, 3], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1356⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2700⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 6744⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5388⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1344⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5388⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 4056⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨34, by decide⟩],
    7067386784741406880268111022345072426552409811872954501516548613552996352⟩,
  ⟨⟨⟨![7950, 8010, 8088, 8160, 10992], 12⟩, [⟨![660, 660, 676, 676, 928], 1⟩, ⟨![668, 668, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 8, 5, 4], ![0, 1, 8, 4, 6], ![0, 9, 3, 4, 6], ![0, 9, 3, 7, 6], ![0, 9, 10, 7, 6], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 9, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2028, 0⟩⟩, [0, 9], [1, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨4056, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 5376⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 5376⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 3⟩], ⟨0, 15468⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 3⟩], ⟨0, 16128⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [7, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [8, 9, 10, 10, 10], [9, 10, 10, 10], [10, 10, 10], [0, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨46, by decide⟩],
    7067386784741406880268111022344898201980546291379661253717543548228730880⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0260_fast : w150D5Packet0260.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0260_checked : w150D5Packet0260.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0260_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0260_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0260) 96745881600000000 1658880 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0261 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7968, 8016, 8088, 9498, 9630], 12⟩, [⟨![672, 672, 672, 792, 792], 1⟩, ⟨![672, 672, 672, 786, 798], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![660, 660, 676, 802, 802], 1⟩, ⟨![672, 672, 676, 790, 790], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![660, 672, 672, 798, 798], 1⟩, ⟨![660, 660, 672, 804, 804], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 7, 3, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 5, 3], ![0, 10, 11, 7, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩], ⟨16176, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨10800, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩], ⟨6288, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨8, 0⟩, ⟨18, 0⟩, ⟨6, 0⟩], ⟨24240, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨9, 0⟩, ⟨2, 0⟩], ⟨8976, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 0, 0], [0, 0], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨58, by decide⟩],
    7067386784741406880268087638319223581249445593902141665147013778357878784⟩,
  ⟨⟨⟨![5976, 6012, 6579, 6849, 6984], 9⟩, [⟨![660, 660, 760, 760, 760], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![660, 660, 747, 747, 786], 1⟩, ⟨![672, 672, 735, 735, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![672, 672, 752, 752, 752], 1⟩, ⟨![660, 672, 756, 756, 756], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨6, 0⟩, ⟨19, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩], ⟨25620, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨25620, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨19, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩], ⟨14400, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨14400, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨64, by decide⟩],
    7067386784741405310992677175675926815036235127964273934140966319037612032⟩,
  ⟨⟨⟨![5976, 6012, 6399, 6669, 7344], 9⟩, [⟨![660, 660, 747, 747, 786], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![672, 672, 735, 735, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨16848, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨16848, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨5628, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨70, by decide⟩],
    7067386784741405310992677175675229916748781045991100942944946057740550144⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0261_fast : w150D5Packet0261.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0261_checked : w150D5Packet0261.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0261_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0261_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0261) 96745881600000000 114130944 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0262 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7968, 8016, 8232, 8892, 10092], 12⟩, [⟨![660, 660, 676, 786, 818], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 6, 4], ![0, 7, 10, 9, 4], ![0, 11, 2, 3, 4], ![0, 11, 8, 3, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 708⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 16⟩], ⟨0, 111540⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1, 3, 5, 6], [2, 4, 7, 8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 37620⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [3, 4, 5, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 7656⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [5, 3, 3, 6, 6, 6], [3, 3, 6, 6, 6], [7, 6, 6, 6], [6, 6, 6], [1, 1], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨82, by decide⟩],
    7067386784741405310992677175675229916748781050942861100086467157269938176⟩,
  ⟨⟨⟨![7968, 8016, 8196, 8304, 10716], 12⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![660, 660, 690, 690, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 708⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨1, 0⟩, ⟨0, 8⟩], ⟨0, 14196⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5412⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2040⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨4704, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2700⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 3372⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 6072⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨7, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨4044, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 9444⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 8, 8], [7, 7, 8, 8], [6, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨94, by decide⟩],
    7067386784741405310992677175675229916748781050942936657950188673546846208⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0262_fast : w150D5Packet0262.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0262_checked : w150D5Packet0262.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0262_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0262_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0262) 96745881600000000 79543296 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0263 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5304, 5328, 5440, 5504, 7224], 8⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![660, 660, 690, 690, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 4⟩], ⟨0, 14196⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 10⟩, ⟨0, 4⟩], ⟨0, 14196⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩], ⟨7428, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨96, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨98, by decide⟩],
    7067386784741405310992677175674881467605054009956350162352178542898315264⟩,
  ⟨⟨⟨![5304, 5352, 5428, 5468, 7248], 8⟩, [⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩], ⟨2028, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 6084⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨3372, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨102, by decide⟩],
    7067386784741405310992677175674881467605054009956350457498957822344298496⟩,
  ⟨⟨⟨![5988, 6020, 6096, 6120, 8176], 9⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![668, 668, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 4056⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨6744, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 6744⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 4056⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨103, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨106, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨108, by decide⟩],
    7067386784741405310992677175674881467605054009956350475927687497544368128⟩,
  ⟨⟨⟨![5292, 5336, 5418, 5438, 7316], 8⟩, [⟨![660, 660, 676, 676, 928], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![668, 668, 676, 676, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5376, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨4056, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨4056, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨109, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨111, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨112, by decide⟩],
    7067386784741405310992677175674707243033190489463057228128682432220102656⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0263_fast : w150D5Packet0263.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0263_checked : w150D5Packet0263.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0263_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0263_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0263) 96745881600000000 2903040 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0264 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5976, 6012, 6144, 7104, 7164], 9⟩, [⟨![660, 660, 676, 802, 802], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![672, 672, 676, 790, 790], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨10800, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 3⟩, ⟨0, 6⟩], ⟨0, 12120⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨5046, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨4386, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨115, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨117, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨118, by decide⟩],
    7067386784741405310992653791649032622302089791985537639558152662349250560⟩,
  ⟨⟨⟨![4680, 4712, 4720, 4728, 6360], 7⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 672, 672, 676, 908], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨119, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨120, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨121, by decide⟩],
    7067386679429115211710971092479439331775360010892506022024066349083394048⟩,
  ⟨⟨⟨![4644, 4708, 4716, 4724, 6408], 7⟩, [⟨![660, 672, 672, 672, 924], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 660⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 660⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨122, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨123, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨124, by decide⟩],
    7067386679429115211710971092479265107203496490399212774225061283759128576⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0264_fast : w150D5Packet0264.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0264_checked : w150D5Packet0264.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0264_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0264_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0264) 96745881600000000 4469760 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0265 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7992, 8080, 8096, 8848, 10184], 12⟩, [⟨![672, 672, 672, 786, 798], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 8, 5, 3, 4], ![0, 8, 5, 6, 4], ![0, 8, 10, 5, 6], ![0, 8, 10, 11, 6], ![0, 8, 11, 6, 4], ![0, 8, 11, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 7164⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨672, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 45⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 135⟩, ⟨294, 0⟩, ⟨6, 0⟩], ⟨147180, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨6, 0⟩, ⟨153, 0⟩, ⟨6, 0⟩], ⟨147180, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨6948, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 38748⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [6, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨125, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨126, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨9, by decide⟩],
    7067386679429115211710924324427393192025704533964369725126217018967588864⟩,
  ⟨⟨⟨![5328, 5384, 5400, 5504, 7184], 8⟩, [⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨6744, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6756, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨13, by decide⟩],
    7067386679429115211710924324427393192025704533964445282989938535244496896⟩,
  ⟨⟨⟨![5328, 5392, 5400, 5488, 7192], 8⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6744, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨6744, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨17, by decide⟩],
    7067386679429115211710924324427393192025704533964445578136717814690480128⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0265_fast : w150D5Packet0265.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0265_checked : w150D5Packet0265.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0265_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0265_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0265) 96745881600000000 5529600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0266 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5976, 6060, 6072, 6156, 8136], 9⟩, [⟨![660, 676, 676, 688, 900], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨12, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨12, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨23, by decide⟩],
    7067386679429115211710924324427044742881977492977859082538707684041949184⟩,
  ⟨⟨⟨![6672, 6728, 6744, 6784, 9072], 10⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 672, 672, 676, 908], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 2, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨4728, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 6744⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1356⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨7404, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨3372, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨31, by decide⟩],
    7067386679429115211710924324427044742881977492977859100967437359242018816⟩,
  ⟨⟨⟨![4632, 4708, 4720, 4744, 6396], 7⟩, [⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨34, by decide⟩],
    7067386679429115211710924324426870518310113972484565853168432293917753344⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0266_fast : w150D5Packet0266.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0266_checked : w150D5Packet0266.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0266_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0266_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0266) 96745881600000000 552960 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0267 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7992, 8080, 8096, 9474, 9558], 12⟩, [⟨![672, 672, 672, 792, 792], 1⟩, ⟨![672, 672, 672, 786, 798], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![660, 676, 676, 794, 794], 1⟩, ⟨![672, 676, 676, 788, 788], 1⟩, ⟨![672, 672, 676, 790, 790], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![660, 672, 672, 798, 798], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 3, 5, 4], ![0, 7, 3, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 9, 5, 4], ![0, 7, 9, 10, 4], ![0, 11, 2, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 10, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩], ⟨13488, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 12⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨0, 2640⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩], ⟨6288, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 4⟩, ⟨6, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [7, 8, 8, 6, 6, 6], [8, 8, 6, 6, 6], [9, 6, 6, 6], [6, 6, 6], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨46, by decide⟩],
    7067386679429115211710900940401195897579013275007046264597902524046901248⟩,
  ⟨⟨⟨![10656, 10792, 11724, 12116, 12312], 16⟩, [⟨![672, 672, 752, 752, 752], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 672, 735, 735, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 676, 739, 739, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![660, 672, 756, 756, 756], 1⟩, ⟨![1980, 2028, 2264, 2264, 2264], 3⟩, ⟨![2016, 2028, 2252, 2252, 2252], 3⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 3], ![0, 1, 8, 2, 3], ![0, 1, 8, 7, 3], ![0, 9, 1, 5, 4], ![0, 9, 1, 6, 4], ![0, 9, 10, 1, 6], ![0, 10, 11, 8, 7], ![0, 10, 1, 8, 7], ![0, 10, 1, 6, 7]], [
      ⟨⟨![⟨0, 11⟩, ⟨0, 41⟩, ⟨4, 0⟩, ⟨8, 0⟩], ⟨0, 25920⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨31584, 0⟩⟩, [0, 1, 6], [2, 3, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 1, 2, 6, 7, 8], [3, 4, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨5664, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨17120, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩], ⟨31584, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨36960, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨51, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨45984, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 171⟩, ⟨0, 18⟩, ⟨0, 18⟩], ⟨0, 185664⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 171⟩, ⟨0, 12⟩, ⟨0, 24⟩], ⟨0, 185664⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [1, 7, 2, 2, 2], [7, 2, 2, 2], [2, 2, 2], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨58, by decide⟩],
    7067386679429113642435490477757899131365802809069178533591855064726634496⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0267_fast : w150D5Packet0267.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0267_checked : w150D5Packet0267.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0267_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0267_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0267) 96745881600000000 22545408 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0268 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7992, 8088, 8452, 8844, 9824], 12⟩, [⟨![660, 676, 739, 739, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 672, 735, 735, 786], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 5, 3], ![0, 6, 5, 3, 7], ![0, 6, 5, 8, 7], ![0, 6, 9, 8, 7], ![0, 10, 3, 4, 11], ![0, 10, 3, 7, 11], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 5, 3, 7], ![0, 10, 5, 8, 7]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 28848⟩⟩, [0, 8], [1, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 28848⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0, 1, 2, 6, 8, 9], [3, 4, 5, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 0⟩], ⟨0, 55920⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 34692⟩⟩, [3, 10], [4, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 34692⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨23472, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨55920, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 23472⟩⟩, [6, 7], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [2, 7, 7, 8, 8], [7, 7, 8, 8], [0, 2, 2], [2, 2], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨70, by decide⟩],
    7067386679429113642435490477757202233078348727096005542395834803429572608⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0268_fast : w150D5Packet0268.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0268_checked : w150D5Packet0268.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0268_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0268_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0268) 96745881600000000 66475008 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0269 : List (ChamberPacket 4) := [
  ⟨⟨⟨![10656, 10784, 10912, 11792, 13456], 16⟩, [⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 3], ![0, 1, 6, 7, 3], ![0, 1, 8, 2, 5], ![0, 1, 8, 6, 2], ![0, 9, 6, 2, 3], ![0, 9, 6, 7, 3], ![0, 9, 10, 7, 3], ![0, 9, 10, 11, 3], ![0, 9, 12, 2, 3], ![0, 9, 12, 11, 3], ![0, 13, 2, 3, 4], ![0, 13, 2, 5, 4], ![0, 13, 14, 3, 4], ![0, 13, 14, 11, 3], ![0, 13, 12, 2, 3], ![0, 13, 12, 11, 3], ![0, 15, 8, 2, 5], ![0, 15, 8, 6, 2], ![0, 15, 13, 2, 5], ![0, 15, 13, 12, 2], ![0, 15, 9, 6, 2], ![0, 15, 9, 12, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 2, 3, 6, 7, 8, 9, 10, 11], [1, 4, 5, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 27528⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨43752, 0⟩⟩, [0, 1, 12, 13, 14, 15, 16, 17], [4, 5, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 47⟩, ⟨0, 8⟩], ⟨0, 111540⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3396⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 38748⟩⟩, [2, 6], [3, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [4, 18, 20, 21], [5, 19, 22, 23]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 15468⟩⟩, [6, 7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 165⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 185460⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨27528, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 7656⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨38748, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨212, 0⟩, ⟨306, 0⟩, ⟨141, 0⟩, ⟨24, 0⟩], ⟨460956, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 212⟩, ⟨0, 165⟩, ⟨0, 141⟩, ⟨0, 24⟩], ⟨0, 365640⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 100⟩, ⟨0, 47⟩, ⟨0, 6⟩], ⟨0, 139068⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 4056⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 135⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨0, 51564⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 265⟩, ⟨0, 30⟩, ⟨0, 141⟩, ⟨0, 30⟩], ⟨0, 314076⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 74580⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 37620⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0], [8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0], [11, 12, 12, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0], [12, 12, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0], [8, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0], [10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0], [13, 14, 14, 15, 15, 2, 2, 2, 2, 2, 2], [14, 14, 15, 15, 2, 2, 2, 2, 2, 2], [16, 17, 17, 2, 2, 2, 2, 2, 2], [17, 17, 2, 2, 2, 2, 2, 2], [18, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [7, 19, 19, 20, 20], [19, 19, 20, 20], [20, 7, 7], [7, 7], [21], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨94, by decide⟩],
    7067386679429113642435490477757202233078348732047765699537355902958960640⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0269_fast : w150D5Packet0269.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0269_checked : w150D5Packet0269.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0269_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0269_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0269) 96745881600000000 32145408 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0270 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9324, 9432, 9532, 9600, 12512], 14⟩, [⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![672, 676, 678, 678, 896], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 7, 4, 5], ![0, 1, 7, 8, 5], ![0, 9, 7, 4, 5], ![0, 9, 7, 8, 5], ![0, 9, 10, 4, 5], ![0, 9, 10, 11, 5], ![0, 9, 12, 8, 5], ![0, 9, 12, 11, 5], ![0, 13, 2, 3, 4], ![0, 13, 2, 4, 5], ![0, 13, 10, 4, 5], ![0, 13, 10, 11, 5], ![0, 13, 11, 2, 5], ![0, 12, 1, 2, 5], ![0, 12, 1, 8, 5], ![0, 12, 11, 2, 5]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 6084⟩⟩, [0, 12], [1, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨4728, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨660, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 6744⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1352⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨5388, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1356⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 6⟩], ⟨0, 3396⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [6, 8, 9, 12, 13, 14, 15, 16], [7, 10, 11, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨0, 660⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨676, 0⟩⟩, [6, 7, 8, 9, 10, 11], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨660, 0⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 8772⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨3364, 0⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 10800⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [9, 10, 10, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13], [10, 10, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13], [14, 9, 9, 12, 12, 12, 12, 12, 13, 13, 13], [9, 9, 12, 12, 12, 12, 12, 13, 13, 13], [15, 12, 12, 12, 12, 12, 13, 13, 13], [12, 12, 12, 12, 12, 13, 13, 13], [0, 16, 16, 5, 9, 9, 9], [16, 16, 5, 9, 9, 9], [14, 17, 9, 9, 9], [17, 9, 9, 9], [9, 9, 9], [18, 19], [19], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨96, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨102, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨103, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨106, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨109, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨111, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨112, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨1, by decide⟩],
    7067386679429113642435490477757202233078348732047841257401077419235868672⟩,
  ⟨⟨⟨![7320, 7420, 7462, 7514, 9884], 11⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![672, 676, 678, 678, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 3, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 5, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4724⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨3372, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 6744⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨676, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3372⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3], [1, 1, 2, 2, 3, 3, 3], [2, 4, 4, 3, 3, 3], [4, 4, 3, 3, 3], [1, 3, 3, 3], [3, 3, 3], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨10, by decide⟩],
    7067386679429113642435490477757202233078348732047841552547856698681851904⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0270_fast : w150D5Packet0270.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0270_checked : w150D5Packet0270.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0270_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0270_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0270) 96745881600000000 1640448 = true := by decide +kernel

end Goldbach.DS7.Finite

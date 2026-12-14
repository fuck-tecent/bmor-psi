import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data038
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data039

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data080 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0406 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9160, 9748, 9796, 10380, 12192, 13524], 18⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 8], ![0, 1, 2, 3, 7, 5], ![0, 1, 2, 3, 7, 8], ![0, 1, 2, 9, 6, 7], ![0, 1, 2, 9, 10, 7], ![0, 1, 2, 10, 4, 5], ![0, 1, 2, 10, 7, 5], ![0, 11, 12, 2, 3, 5], ![0, 11, 2, 3, 4, 5], ![0, 13, 12, 2, 3, 5], ![0, 13, 2, 6, 7, 8], ![0, 13, 2, 3, 7, 5], ![0, 13, 2, 3, 7, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨61380, 0⟩⟩, [0], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 95856⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [1, 4, 5, 11], [2, 3, 6, 7, 12, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨63612, 0⟩⟩, [1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6696⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨69630, 0⟩⟩, [8, 9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨43, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91392, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91392, 0⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 2, 2, 3, 3, 3, 3], [6, 5, 5, 5, 5, 2, 2, 3, 3, 3, 3], [5, 5, 5, 5, 2, 2, 3, 3, 3, 3], [7, 4, 4, 2, 2, 3, 3, 3, 3], [4, 4, 2, 2, 3, 3, 3, 3], [8, 2, 2, 3, 3, 3, 3], [2, 2, 3, 3, 3, 3], [9, 10, 10, 10, 10], [10, 10, 10, 10], [11, 11, 11], [4, 4], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317286351912078851746737159699394805782970278306256478814182052698628004597844672512⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0406_fast : w150D6Packet0406.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0406_checked : w150D6Packet0406.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0406_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0406_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0406) 32651735040000000000000 7503052800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0407 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7134, 8234, 8822, 9116, 10231, 10463], 15⟩, [⟨![1368, 1792, 1792, 1792, 2028, 2028], 3⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![456, 558, 558, 558, 735, 735], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 4, 5, 7], ![0, 1, 4, 5, 7, 8], ![0, 9, 1, 2, 3, 5], ![0, 9, 1, 2, 5, 7], ![0, 9, 1, 5, 7, 8], ![0, 9, 10, 2, 3, 5], ![0, 9, 10, 2, 5, 7], ![0, 9, 10, 11, 3, 5], ![0, 12, 1, 2, 3, 6]], [
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨51, 0⟩], ⟨32652, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩], ⟨143748, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨59, 0⟩], ⟨47052, 0⟩⟩, [0, 1, 2, 3], [10]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 98⟩], ⟨0, 178224⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 49⟩, ⟨0, 98⟩], ⟨0, 178224⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨143748, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 59⟩, ⟨0, 0⟩], ⟨0, 118296⟩⟩, [4, 5, 6, 7, 8, 9], [10]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨143748, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4], [1, 2, 3, 3, 3, 3, 3, 3, 4], [2, 3, 3, 3, 3, 3, 3, 4], [3, 3, 3, 3, 3, 3, 4], [5, 6, 7, 7, 7, 8], [6, 7, 7, 7, 8], [7, 7, 7, 8], [5, 9, 8], [9, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0710 w150MassD6Chunk0710_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0710 w150MassD6Chunk0710_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0710 w150MassD6Chunk0710_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0710 w150MassD6Chunk0710_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0710 w150MassD6Chunk0710_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0711 w150MassD6Chunk0711_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0711 w150MassD6Chunk0711_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0711 w150MassD6Chunk0711_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0711 w150MassD6Chunk0711_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0711 w150MassD6Chunk0711_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078636067163822494276445523801531772436980115327845193277852107799527424⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0407_fast : w150D6Packet0407.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0407_checked : w150D6Packet0407.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0407_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0407_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0407) 32651735040000000000000 3037940635200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0408 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5766, 6418, 7006, 7332, 8144, 8534], 12⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 5, 7], ![0, 1, 8, 9, 2, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 4], ![0, 10, 2, 4, 5, 7], ![0, 10, 4, 5, 7, 11]], [
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨32652, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 87336⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 59148⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [1, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 6, 7], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0712 w150MassD6Chunk0712_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0712 w150MassD6Chunk0712_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0712 w150MassD6Chunk0712_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0712 w150MassD6Chunk0712_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0712 w150MassD6Chunk0712_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0713 w150MassD6Chunk0713_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0713 w150MassD6Chunk0713_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0713 w150MassD6Chunk0713_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0713 w150MassD6Chunk0713_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0713 w150MassD6Chunk0713_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078636067163822494276448446804806434242816522658824999616223286074015744⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0408_fast : w150D6Packet0408.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0408_checked : w150D6Packet0408.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0408_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0408_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0408) 32651735040000000000000 271289088000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0409 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6780, 7412, 8240, 8264, 9488, 10216], 14⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 5, 6], ![0, 1, 4, 6, 8, 9], ![0, 1, 4, 6, 7, 9], ![0, 1, 4, 5, 6, 8], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 4, 6, 7], ![0, 10, 2, 4, 5, 6], ![0, 10, 11, 2, 6, 7], ![0, 10, 11, 2, 3, 4], ![0, 10, 11, 2, 4, 7], ![0, 10, 11, 12, 3, 4], ![0, 13, 10, 12, 3, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨59148, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 95856⟩⟩, [0, 1, 2, 3, 4, 5], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [1, 3, 4], [2, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52860⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 32652⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 51⟩], ⟨0, 89568⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 146484⟩⟩, [6, 7, 8], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 191172⟩⟩, [6, 7, 8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨98, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨179136, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [9], [10, 11, 12]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨98, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨113832, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 148308⟩⟩, [10, 11], [12]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [5, 4, 2, 2, 2, 2, 2, 2, 2, 3], [4, 2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 3], [6, 6, 7, 8, 8, 8, 9], [10, 7, 8, 8, 8, 9], [7, 8, 8, 8, 9], [11, 11, 11, 9], [12, 13, 9], [13, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0714 w150MassD6Chunk0714_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0714 w150MassD6Chunk0714_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0714 w150MassD6Chunk0714_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0714 w150MassD6Chunk0714_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0714 w150MassD6Chunk0714_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0715 w150MassD6Chunk0715_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0715 w150MassD6Chunk0715_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0715 w150MassD6Chunk0715_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0715 w150MassD6Chunk0715_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0715 w150MassD6Chunk0715_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317286351912078636067163822494276448446849407924639875233640695979702717015679565824⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0409_fast : w150D6Packet0409.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0409_checked : w150D6Packet0409.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0409_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0409_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0409) 32651735040000000000000 22129459200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0410 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6890, 7820, 7840, 7856, 9480, 10514], 14⟩, [⟨![1368, 1682, 1682, 1682, 2028, 2358], 3⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 4, 7], ![0, 1, 2, 6, 8, 7], ![0, 1, 9, 2, 6, 8], ![0, 1, 9, 2, 8, 7], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 2, 4, 5], ![0, 10, 1, 2, 4, 7], ![0, 10, 1, 9, 2, 7], ![0, 10, 11, 9, 2, 7]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨196, 0⟩, ⟨98, 0⟩, ⟨149, 0⟩], ⟨263736, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨32652, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨23220, 0⟩⟩, [0, 1, 2, 3], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 149⟩, ⟨0, 145⟩, ⟨0, 149⟩], ⟨0, 263736⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨32652, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 204⟩, ⟨0, 196⟩, ⟨196, 0⟩, ⟨0, 0⟩, ⟨2601, 0⟩], ⟨1665252, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨32652, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2358⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 149⟩, ⟨0, 149⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 175212⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 149⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 175212⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 149⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 175212⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 149⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 244164⟩⟩, [7, 8, 9], [10]⟩]⟩,
    [[0, 0, 0, 1, 2, 3, 4, 4, 4, 4], [5, 6, 1, 2, 3, 4, 4, 4, 4], [7, 1, 2, 3, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4], [8, 3, 4, 4, 4, 4], [3, 4, 4, 4, 4], [9, 9, 9, 9], [10, 11, 12], [11, 12], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0716 w150MassD6Chunk0716_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317286351912078636067163822494276448446849582149211089717026672374048155768962678784⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0410_fast : w150D6Packet0410.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0410_checked : w150D6Packet0410.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0410_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0410_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0410) 32651735040000000000000 447283200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0411Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9625, 10116, 10970, 12743, 13568, 14978], 20⟩, [⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 8], ![0, 1, 2, 3, 6, 8], ![0, 1, 2, 3, 4, 9], ![0, 1, 2, 3, 7, 9], ![0, 1, 3, 7, 10, 11], ![0, 1, 3, 7, 8, 11], ![0, 1, 3, 6, 8, 11], ![0, 1, 3, 4, 9, 12], ![0, 1, 3, 7, 9, 12], ![0, 1, 3, 7, 10, 12], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 2, 4, 9], ![0, 13, 1, 4, 9, 12], ![0, 13, 14, 2, 4, 5], ![0, 13, 14, 2, 4, 9], ![0, 13, 14, 15, 2, 9], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 5], ![0, 16, 2, 3, 7, 8], ![0, 16, 2, 3, 6, 8], ![0, 16, 2, 3, 4, 9], ![0, 16, 2, 3, 7, 9], ![0, 16, 17, 2, 7, 8], ![0, 16, 17, 2, 7, 9], ![0, 16, 17, 15, 2, 9], ![0, 16, 14, 2, 4, 5], ![0, 16, 14, 2, 4, 9], ![0, 16, 14, 15, 2, 9]], [
      ⟨⟨![⟨35, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨43, 0⟩, ⟨94, 0⟩], ⟨99708, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨76488, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨30048, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨76488, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨30048, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 53268⟩⟩, [2, 6, 7], [3, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 23220⟩⟩, [2, 3, 6, 7, 8, 20, 21, 24], [4, 5, 9, 10, 11, 22, 23, 25]⟩,
      ⟨⟨![⟨1849, 0⟩, ⟨0, 172⟩, ⟨0, 172⟩, ⟨2225, 0⟩, ⟨2021, 0⟩], ⟨3502056, 0⟩⟩, [4, 9], [5, 10, 11]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 53268⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1849, 0⟩, ⟨16, 0⟩, ⟨0, 360⟩, ⟨2225, 0⟩, ⟨2021, 0⟩], ⟨3502056, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18060, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨54180, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 88656⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [15, 18, 19, 27], [16, 22, 23, 28]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 51⟩], ⟨0, 84696⟩⟩, [15, 16, 27, 28], [17, 29]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 16⟩, ⟨0, 8⟩, ⟨0, 12⟩, ⟨39, 0⟩], ⟨708, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 55⟩], ⟨0, 93720⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨16, 0⟩, ⟨8, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 57624⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨45732, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 137⟩, ⟨0, 43⟩, ⟨0, 90⟩, ⟨0, 141⟩], ⟨0, 287736⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨0, 47⟩], ⟨0, 75672⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 7, 8, 8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [18, 19, 19, 16, 16, 20, 20, 20, 21, 21, 21], [19, 19, 16, 16, 20, 20, 20, 21, 21, 21], [22, 8, 8, 20, 20, 20, 21, 21, 21], [8, 8, 20, 20, 20, 21, 21, 21], [23, 20, 20, 20, 21, 21, 21], [20, 20, 20, 21, 21, 21], [8, 24, 25, 25, 25], [24, 25, 25, 25], [25, 25, 25], [16, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0719 w150MassD6Chunk0719_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0719 w150MassD6Chunk0719_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0719 w150MassD6Chunk0719_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0719 w150MassD6Chunk0719_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0719 w150MassD6Chunk0719_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0719 w150MassD6Chunk0719_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0720 w150MassD6Chunk0720_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0720 w150MassD6Chunk0720_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0720 w150MassD6Chunk0720_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0720 w150MassD6Chunk0720_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0720 w150MassD6Chunk0720_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078858434067680652776161100720260504360657869652763259064636763686305792⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_misc : w150D6Packet0411Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_vertices01 : sliceAll w150D6Packet0411Packet.geometry.vertices (fastVertexTest w150D6Packet0411Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_vertices02 : sliceAll w150D6Packet0411Packet.geometry.vertices (fastVertexTest w150D6Packet0411Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_vertices03 : sliceAll w150D6Packet0411Packet.geometry.vertices (fastVertexTest w150D6Packet0411Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_vertices04 : sliceAll w150D6Packet0411Packet.geometry.vertices (fastVertexTest w150D6Packet0411Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_vertices05 : sliceAll w150D6Packet0411Packet.geometry.vertices (fastVertexTest w150D6Packet0411Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_vertices_all : sliceLedger w150D6Packet0411Packet.geometry.vertices (fastVertexTest w150D6Packet0411Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0411_vertices01, w150D6Packet0411_vertices02, w150D6Packet0411_vertices03, w150D6Packet0411_vertices04, w150D6Packet0411_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_vertices_all_standard : sliceLedger w150D6Packet0411Packet.geometry.vertices (w150D6Packet0411Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0411_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_planes01 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_planes02 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_planes03 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_planes04 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_planes05 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_planes06 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_planes07 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_planes08 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_planes09 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_planes_all : sliceLedger w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0411_planes01, w150D6Packet0411_planes02, w150D6Packet0411_planes03, w150D6Packet0411_planes04, w150D6Packet0411_planes05, w150D6Packet0411_planes06, w150D6Packet0411_planes07, w150D6Packet0411_planes08, w150D6Packet0411_planes09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_pairs01 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_pairs02 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_pairs03 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_pairs04 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_pairs05 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_pairs06 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_pairs07 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_pairs08 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_pairs_all : sliceLedger (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0411_pairs01, w150D6Packet0411_pairs02, w150D6Packet0411_pairs03, w150D6Packet0411_pairs04, w150D6Packet0411_pairs05, w150D6Packet0411_pairs06, w150D6Packet0411_pairs07, w150D6Packet0411_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_volumes01 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_volumes02 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_volumes03 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_volumes04 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_volumes05 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_volumes06 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_volumes07 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_volumes08 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_volumes09 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_volumes10 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_volumes_all : sliceLedger (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0411_volumes01, w150D6Packet0411_volumes02, w150D6Packet0411_volumes03, w150D6Packet0411_volumes04, w150D6Packet0411_volumes05, w150D6Packet0411_volumes06, w150D6Packet0411_volumes07, w150D6Packet0411_volumes08, w150D6Packet0411_volumes09, w150D6Packet0411_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0411 : List (ChamberPacket 5) := [w150D6Packet0411Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_checked : w150D6Packet0411.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0411_misc w150D6Packet0411_vertices_all_standard w150D6Packet0411_planes_all w150D6Packet0411_pairs_all w150D6Packet0411_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0411_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0411) 32651735040000000000000 273376320000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0412Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9248, 9534, 10106, 12250, 13052, 14210], 19⟩, [⟨![1478, 1478, 1478, 1980, 2028, 2358], 3⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![524, 524, 524, 592, 718, 718], 1⟩, ⟨![524, 524, 524, 660, 684, 684], 1⟩, ⟨![524, 524, 524, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 3, 8, 9], ![0, 1, 2, 3, 6, 9], ![0, 1, 2, 10, 8, 9], ![0, 1, 11, 2, 3, 4], ![0, 1, 11, 2, 7, 4], ![0, 1, 11, 2, 7, 12], ![0, 1, 11, 2, 10, 12], ![0, 1, 11, 2, 3, 8], ![0, 1, 11, 2, 10, 8], ![0, 13, 1, 7, 4, 5], ![0, 13, 1, 11, 7, 4], ![0, 13, 1, 11, 7, 12], ![0, 13, 14, 1, 11, 12], ![0, 13, 15, 14, 1, 11], ![0, 16, 1, 10, 8, 9], ![0, 16, 1, 11, 10, 8], ![0, 16, 1, 11, 10, 12], ![0, 16, 15, 14, 1, 11], ![0, 16, 14, 1, 11, 12]], [
      ⟨⟨![⟨0, 12⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 45732⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨45732, 0⟩⟩, [0, 1, 6], [2, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 23220⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2814, 0⟩⟩, [0, 1, 2, 12], [6, 7, 8, 9, 10, 11, 13, 14]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨55, 0⟩], ⟨51012, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨208, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨208, 0⟩, ⟨251, 0⟩], ⟨451800, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16]⟩,
      ⟨⟨![⟨184, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨141, 0⟩, ⟨141, 0⟩], ⟨321396, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 184⟩, ⟨4, 0⟩, ⟨0, 90⟩, ⟨0, 90⟩, ⟨0, 141⟩], ⟨0, 287736⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨184, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨90, 0⟩, ⟨141, 0⟩], ⟨287736, 0⟩⟩, [3, 4, 10], [5, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [3, 4, 5, 17], [6, 7, 8, 9, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [6, 7, 13], [8, 9, 14]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨12, 0⟩, ⟨0, 39⟩], ⟨0, 708⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6288, 0⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨6948, 0⟩⟩, [12, 13, 14, 15], [16]⟩,
      ⟨⟨![⟨196, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨141, 0⟩, ⟨0, 0⟩], ⟨243816, 0⟩⟩, [12, 13, 14, 15], [17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 82740⟩⟩, [16], [17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨57, 0⟩, ⟨102, 0⟩], ⟨106572, 0⟩⟩, [17, 18, 19], [20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨51, 0⟩], ⟨38436, 0⟩⟩, [17, 18, 19], [21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 63⟩, ⟨0, 102⟩], ⟨0, 110532⟩⟩, [20], [21]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [7, 8, 9, 9, 9, 9, 9, 9, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [8, 9, 9, 9, 9, 9, 9, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [9, 9, 9, 9, 9, 9, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [1, 10, 10, 2, 2, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [10, 10, 2, 2, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [11, 12, 12, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [12, 12, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [8, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [3, 3, 13, 14, 15, 15, 15, 15, 15], [10, 13, 14, 15, 15, 15, 15, 15], [13, 14, 15, 15, 15, 15, 15], [14, 15, 15, 15, 15, 15], [16, 16, 16, 16, 16], [9, 9, 17, 18], [19, 17, 18], [17, 18], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0723 w150MassD6Chunk0723_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0723 w150MassD6Chunk0723_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0723 w150MassD6Chunk0723_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0723 w150MassD6Chunk0723_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0723 w150MassD6Chunk0723_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0724 w150MassD6Chunk0724_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0724 w150MassD6Chunk0724_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0724 w150MassD6Chunk0724_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0724 w150MassD6Chunk0724_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0724 w150MassD6Chunk0724_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0725 w150MassD6Chunk0725_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0725 w150MassD6Chunk0725_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0725 w150MassD6Chunk0725_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0725 w150MassD6Chunk0725_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0725 w150MassD6Chunk0725_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0726 w150MassD6Chunk0726_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0726 w150MassD6Chunk0726_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078858434067680652776161100006636658007678087579945302868564382582833152⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_misc : w150D6Packet0412Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_vertices01 : sliceAll w150D6Packet0412Packet.geometry.vertices (fastVertexTest w150D6Packet0412Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_vertices02 : sliceAll w150D6Packet0412Packet.geometry.vertices (fastVertexTest w150D6Packet0412Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_vertices03 : sliceAll w150D6Packet0412Packet.geometry.vertices (fastVertexTest w150D6Packet0412Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_vertices04 : sliceAll w150D6Packet0412Packet.geometry.vertices (fastVertexTest w150D6Packet0412Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_vertices05 : sliceAll w150D6Packet0412Packet.geometry.vertices (fastVertexTest w150D6Packet0412Packet witness150Geometry) 16 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_vertices_all : sliceLedger w150D6Packet0412Packet.geometry.vertices (fastVertexTest w150D6Packet0412Packet witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0412_vertices01, w150D6Packet0412_vertices02, w150D6Packet0412_vertices03, w150D6Packet0412_vertices04, w150D6Packet0412_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_vertices_all_standard : sliceLedger w150D6Packet0412Packet.geometry.vertices (w150D6Packet0412Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0412_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_planes01 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_planes02 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_planes03 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_planes04 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_planes05 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_planes06 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_planes07 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_planes_all : sliceLedger w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0412_planes01, w150D6Packet0412_planes02, w150D6Packet0412_planes03, w150D6Packet0412_planes04, w150D6Packet0412_planes05, w150D6Packet0412_planes06, w150D6Packet0412_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_pairs01 : sliceAll (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_pairs02 : sliceAll (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_pairs03 : sliceAll (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_pairs04 : sliceAll (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_pairs05 : sliceAll (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_pairs06 : sliceAll (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 20 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_pairs_all : sliceLedger (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0412_pairs01, w150D6Packet0412_pairs02, w150D6Packet0412_pairs03, w150D6Packet0412_pairs04, w150D6Packet0412_pairs05, w150D6Packet0412_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_volumes01 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_volumes02 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_volumes03 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_volumes04 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_volumes05 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_volumes06 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_volumes07 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_volumes08 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_volumes_all : sliceLedger (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0412_volumes01, w150D6Packet0412_volumes02, w150D6Packet0412_volumes03, w150D6Packet0412_volumes04, w150D6Packet0412_volumes05, w150D6Packet0412_volumes06, w150D6Packet0412_volumes07, w150D6Packet0412_volumes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0412 : List (ChamberPacket 5) := [w150D6Packet0412Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_checked : w150D6Packet0412.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0412_misc w150D6Packet0412_vertices_all_standard w150D6Packet0412_planes_all w150D6Packet0412_pairs_all w150D6Packet0412_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0412_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0412) 32651735040000000000000 6725166039600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0413Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9856, 9904, 11104, 12496, 13552, 15088], 20⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 7, 6], ![0, 1, 2, 4, 8, 9], ![0, 1, 2, 4, 5, 9], ![0, 1, 2, 10, 8, 9], ![0, 1, 2, 10, 9, 11], ![0, 1, 2, 5, 9, 11], ![0, 1, 2, 5, 7, 11], ![0, 1, 2, 3, 4, 8], ![0, 1, 2, 3, 12, 8], ![0, 1, 2, 10, 12, 8], ![0, 13, 14, 5, 7, 6], ![0, 13, 1, 5, 7, 6], ![0, 13, 1, 5, 9, 11], ![0, 13, 1, 5, 7, 11], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 3, 5, 6], ![0, 15, 2, 5, 7, 6], ![0, 15, 14, 5, 7, 6]], [
      ⟨⟨![⟨118, 0⟩, ⟨0, 223⟩, ⟨12, 0⟩, ⟨0, 141⟩, ⟨0, 141⟩], ⟨0, 229464⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨0, 86⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨0, 94⟩], ⟨0, 99708⟩⟩, [0, 1, 3, 4], [2, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨30048, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨76488, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 76488⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨53268, 0⟩⟩, [3, 4, 9, 10], [5, 6, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨23220, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 23220⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨172, 0⟩, ⟨0, 1849⟩, ⟨172, 0⟩, ⟨0, 2225⟩, ⟨0, 2021⟩], ⟨0, 3502056⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨1770, 0⟩, ⟨0, 3447⟩, ⟨172, 0⟩, ⟨0, 2225⟩, ⟨0, 2021⟩], ⟨0, 3502056⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨76488, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨88656, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 164772⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨54180, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 3960⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨0, 35⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨33768, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨0, 35⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨0, 39⟩], ⟨0, 708⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 35⟩, ⟨12, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 57624⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [6, 7, 7, 1, 1, 8, 8, 8, 4, 4, 4, 4, 5, 5, 5, 5], [7, 7, 1, 1, 8, 8, 8, 4, 4, 4, 4, 5, 5, 5, 5], [9, 10, 10, 8, 8, 8, 4, 4, 4, 4, 5, 5, 5, 5], [10, 10, 8, 8, 8, 4, 4, 4, 4, 5, 5, 5, 5], [11, 8, 8, 8, 4, 4, 4, 4, 5, 5, 5, 5], [8, 8, 8, 4, 4, 4, 4, 5, 5, 5, 5], [12, 7, 4, 4, 4, 4, 5, 5, 5, 5], [7, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 5, 5, 5, 5], [13, 13, 13, 14, 14, 14, 14], [15, 15, 14, 14, 14, 14], [16, 14, 14, 14, 14], [14, 14, 14, 14], [17, 18, 19], [18, 19], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0726 w150MassD6Chunk0726_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0726 w150MassD6Chunk0726_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0726 w150MassD6Chunk0726_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317286351912078858434067680652776161100764861994757716580634634239151130493291855872⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_misc : w150D6Packet0413Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_vertices01 : sliceAll w150D6Packet0413Packet.geometry.vertices (fastVertexTest w150D6Packet0413Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_vertices02 : sliceAll w150D6Packet0413Packet.geometry.vertices (fastVertexTest w150D6Packet0413Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_vertices03 : sliceAll w150D6Packet0413Packet.geometry.vertices (fastVertexTest w150D6Packet0413Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_vertices04 : sliceAll w150D6Packet0413Packet.geometry.vertices (fastVertexTest w150D6Packet0413Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_vertices_all : sliceLedger w150D6Packet0413Packet.geometry.vertices (fastVertexTest w150D6Packet0413Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0413_vertices01, w150D6Packet0413_vertices02, w150D6Packet0413_vertices03, w150D6Packet0413_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_vertices_all_standard : sliceLedger w150D6Packet0413Packet.geometry.vertices (w150D6Packet0413Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0413_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_planes01 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_planes02 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_planes03 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_planes04 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_planes05 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_planes06 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_planes07 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_planes_all : sliceLedger w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0413_planes01, w150D6Packet0413_planes02, w150D6Packet0413_planes03, w150D6Packet0413_planes04, w150D6Packet0413_planes05, w150D6Packet0413_planes06, w150D6Packet0413_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_pairs01 : sliceAll (List.range w150D6Packet0413Packet.geometry.faces.length) w150D6Packet0413Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_pairs02 : sliceAll (List.range w150D6Packet0413Packet.geometry.faces.length) w150D6Packet0413Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_pairs03 : sliceAll (List.range w150D6Packet0413Packet.geometry.faces.length) w150D6Packet0413Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_pairs04 : sliceAll (List.range w150D6Packet0413Packet.geometry.faces.length) w150D6Packet0413Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_pairs05 : sliceAll (List.range w150D6Packet0413Packet.geometry.faces.length) w150D6Packet0413Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_pairs_all : sliceLedger (List.range w150D6Packet0413Packet.geometry.faces.length) w150D6Packet0413Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0413_pairs01, w150D6Packet0413_pairs02, w150D6Packet0413_pairs03, w150D6Packet0413_pairs04, w150D6Packet0413_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_volumes01 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_volumes02 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_volumes03 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_volumes04 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_volumes05 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_volumes06 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_volumes07 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_volumes_all : sliceLedger (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0413_volumes01, w150D6Packet0413_volumes02, w150D6Packet0413_volumes03, w150D6Packet0413_volumes04, w150D6Packet0413_volumes05, w150D6Packet0413_volumes06, w150D6Packet0413_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0413 : List (ChamberPacket 5) := [w150D6Packet0413Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_checked : w150D6Packet0413.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0413_misc w150D6Packet0413_vertices_all_standard w150D6Packet0413_planes_all w150D6Packet0413_pairs_all w150D6Packet0413_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0413_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0413) 32651735040000000000000 17696870400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0414 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7227, 7259, 7291, 8413, 9480, 10730], 14⟩, [⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 5], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 9, 3]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨31, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨57624, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 8⟩, ⟨31, 0⟩, ⟨0, 12⟩, ⟨39, 0⟩], ⟨708, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 8⟩, ⟨31, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 33768⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨35, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 33768⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨13, by decide⟩],
    161390602950985728260060282036102158317286351912078858434067680652776161100765036219328931064020610633496569246574968832⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0414_fast : w150D6Packet0414.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0414_checked : w150D6Packet0414.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0414_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0414_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0414) 32651735040000000000000 141926400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0415 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7950, 8378, 9138, 9954, 10848, 11332], 16⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 4, 8, 7], ![0, 1, 4, 5, 7, 9], ![0, 1, 4, 8, 10, 9], ![0, 1, 4, 8, 7, 9], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 5, 6], ![0, 11, 2, 4, 5, 7], ![0, 11, 2, 4, 8, 7], ![0, 11, 12, 2, 5, 6], ![0, 11, 12, 2, 5, 7], ![0, 11, 12, 13, 2, 7], ![0, 11, 13, 2, 8, 7]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨107544, 0⟩⟩, [2, 4], [3, 5, 6]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 107544⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [7, 8, 11], [9, 10, 12]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [7, 8, 9, 10], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨15744, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 51⟩], ⟨0, 84696⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [11, 12, 13], [14]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3, 3, 3, 3], [5, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3], [0, 6, 6, 7, 7, 7, 8], [6, 6, 7, 7, 7, 8], [9, 7, 7, 7, 8], [7, 7, 7, 8], [6, 10, 11], [10, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0730 w150MassD6Chunk0730_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0730 w150MassD6Chunk0730_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0730 w150MassD6Chunk0730_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0730 w150MassD6Chunk0730_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0730 w150MassD6Chunk0730_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0731 w150MassD6Chunk0731_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0731 w150MassD6Chunk0731_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078851694081013865116212433966488749452989460366657623921516487800520704⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0415_fast : w150D6Packet0415.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0415_checked : w150D6Packet0415.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0415_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0415_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0415) 32651735040000000000000 187499827200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0416Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9594, 9966, 10710, 12062, 12926, 13142], 19⟩, [⟨![1588, 1588, 1588, 1980, 2028, 2028], 3⟩, ⟨![524, 524, 524, 592, 718, 718], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩, ⟨![524, 524, 524, 660, 676, 692], 1⟩, ⟨![524, 524, 524, 660, 684, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 2, 3, 4, 6, 5], ![0, 2, 3, 4, 7, 6], ![0, 2, 3, 7, 6, 8], ![0, 2, 3, 7, 9, 8], ![0, 2, 7, 6, 8, 10], ![0, 2, 7, 9, 8, 10], ![0, 2, 7, 9, 11, 10], ![0, 12, 2, 3, 4, 7], ![0, 12, 2, 3, 7, 9], ![0, 12, 2, 7, 9, 11], ![0, 12, 13, 2, 3, 9], ![0, 12, 13, 2, 9, 11], ![0, 12, 13, 14, 2, 11], ![0, 15, 1, 2, 3, 5], ![0, 15, 2, 3, 6, 5], ![0, 15, 2, 3, 6, 8], ![0, 15, 2, 6, 8, 10], ![0, 15, 16, 1, 2, 3]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 55⟩], ⟨0, 44316⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨109368, 0⟩⟩, [0], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨0, 73068⟩⟩, [0], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨98, 0⟩, ⟨98, 0⟩, ⟨0, 16⟩, ⟨0, 849⟩], ⟨0, 489204⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [1, 2, 8, 15], [3, 4, 9, 16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [1, 2, 3, 4, 8, 9, 11, 15, 16], [5, 6, 7, 10, 12, 17]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨132084, 0⟩⟩, [1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨0, 55428⟩⟩, [1, 2, 3, 4, 5, 6, 7], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨1739, 0⟩, ⟨2303, 0⟩, ⟨2303, 0⟩, ⟨1935, 0⟩, ⟨0, 564⟩], ⟨4254456, 0⟩⟩, [3, 5], [4, 6, 7]⟩,
      ⟨⟨![⟨1739, 0⟩, ⟨2401, 0⟩, ⟨2205, 0⟩, ⟨1935, 0⟩, ⟨0, 564⟩], ⟨4254456, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨134724, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 80988⟩⟩, [8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨134724, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 6⟩, ⟨0, 51⟩], ⟨0, 38436⟩⟩, [14], [15, 16, 17]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨63, 0⟩, ⟨102, 0⟩], ⟨110532, 0⟩⟩, [14], [18]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨57, 0⟩, ⟨102, 0⟩], ⟨106572, 0⟩⟩, [15, 16, 17], [18]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [8, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [8, 8, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [9, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [4, 5, 10, 10, 10, 11, 11, 11, 11, 11], [5, 10, 10, 10, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11], [5, 12, 11, 11, 11, 11, 11], [12, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11], [13, 13, 13, 14], [4, 5, 15], [5, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0731 w150MassD6Chunk0731_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0731 w150MassD6Chunk0731_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0731 w150MassD6Chunk0731_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0732 w150MassD6Chunk0732_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0732 w150MassD6Chunk0732_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0732 w150MassD6Chunk0732_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0732 w150MassD6Chunk0732_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0732 w150MassD6Chunk0732_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0733 w150MassD6Chunk0733_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0733 w150MassD6Chunk0733_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0733 w150MassD6Chunk0733_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0733 w150MassD6Chunk0733_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0733 w150MassD6Chunk0733_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0733 w150MassD6Chunk0733_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0734 w150MassD6Chunk0734_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0734 w150MassD6Chunk0734_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0734 w150MassD6Chunk0734_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0734 w150MassD6Chunk0734_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0734 w150MassD6Chunk0734_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078851694081013865116212433252864903100009678293839667725444106697048064⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_misc : w150D6Packet0416Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_vertices01 : sliceAll w150D6Packet0416Packet.geometry.vertices (fastVertexTest w150D6Packet0416Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_vertices02 : sliceAll w150D6Packet0416Packet.geometry.vertices (fastVertexTest w150D6Packet0416Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_vertices03 : sliceAll w150D6Packet0416Packet.geometry.vertices (fastVertexTest w150D6Packet0416Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_vertices04 : sliceAll w150D6Packet0416Packet.geometry.vertices (fastVertexTest w150D6Packet0416Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_vertices05 : sliceAll w150D6Packet0416Packet.geometry.vertices (fastVertexTest w150D6Packet0416Packet witness150Geometry) 16 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_vertices_all : sliceLedger w150D6Packet0416Packet.geometry.vertices (fastVertexTest w150D6Packet0416Packet witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0416_vertices01, w150D6Packet0416_vertices02, w150D6Packet0416_vertices03, w150D6Packet0416_vertices04, w150D6Packet0416_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_vertices_all_standard : sliceLedger w150D6Packet0416Packet.geometry.vertices (w150D6Packet0416Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0416_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_planes01 : sliceAll w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_planes02 : sliceAll w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_planes03 : sliceAll w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_planes04 : sliceAll w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_planes05 : sliceAll w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_planes06 : sliceAll w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_planes_all : sliceLedger w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0416_planes01, w150D6Packet0416_planes02, w150D6Packet0416_planes03, w150D6Packet0416_planes04, w150D6Packet0416_planes05, w150D6Packet0416_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_pairs01 : sliceAll (List.range w150D6Packet0416Packet.geometry.faces.length) w150D6Packet0416Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_pairs02 : sliceAll (List.range w150D6Packet0416Packet.geometry.faces.length) w150D6Packet0416Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_pairs03 : sliceAll (List.range w150D6Packet0416Packet.geometry.faces.length) w150D6Packet0416Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_pairs04 : sliceAll (List.range w150D6Packet0416Packet.geometry.faces.length) w150D6Packet0416Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_pairs05 : sliceAll (List.range w150D6Packet0416Packet.geometry.faces.length) w150D6Packet0416Packet.pairTests 16 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_pairs_all : sliceLedger (List.range w150D6Packet0416Packet.geometry.faces.length) w150D6Packet0416Packet.pairTests 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0416_pairs01, w150D6Packet0416_pairs02, w150D6Packet0416_pairs03, w150D6Packet0416_pairs04, w150D6Packet0416_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_volumes01 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_volumes02 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_volumes03 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_volumes04 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_volumes05 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_volumes06 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_volumes07 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_volumes_all : sliceLedger (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0416_volumes01, w150D6Packet0416_volumes02, w150D6Packet0416_volumes03, w150D6Packet0416_volumes04, w150D6Packet0416_volumes05, w150D6Packet0416_volumes06, w150D6Packet0416_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0416 : List (ChamberPacket 5) := [w150D6Packet0416Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_checked : w150D6Packet0416.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0416_misc w150D6Packet0416_vertices_all_standard w150D6Packet0416_planes_all w150D6Packet0416_pairs_all w150D6Packet0416_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0416_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0416) 32651735040000000000000 1747588742400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0417 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8684, 8724, 9720, 10320, 11516, 12236], 17⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 8, 6, 4], ![0, 1, 9, 2, 6, 7], ![0, 1, 9, 2, 8, 6], ![0, 1, 9, 6, 7, 10], ![0, 11, 9, 2, 6, 7], ![0, 11, 9, 2, 8, 6], ![0, 11, 9, 6, 7, 10], ![0, 11, 12, 6, 7, 10]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 107544⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 55092⟩⟩, [0], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨705, 0⟩, ⟨0, 893⟩, ⟨0, 94⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 215088⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 50628⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨53, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 53⟩, ⟨0, 6⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 63612⟩⟩, [4, 5, 7, 8], [6, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 53⟩, ⟨0, 6⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [7, 8, 9], [10]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 3, 3, 3, 3], [4, 5, 2, 2, 2, 3, 3, 3, 3], [5, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [6, 7, 3, 3, 3, 3], [7, 3, 3, 3, 3], [3, 3, 3, 3], [6, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0734 w150MassD6Chunk0734_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0735 w150MassD6Chunk0735_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0735 w150MassD6Chunk0735_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0735 w150MassD6Chunk0735_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0735 w150MassD6Chunk0735_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0735 w150MassD6Chunk0735_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078851694081013865116212434011090239850048171348528604008010217406070784⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0417_fast : w150D6Packet0417.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0417_checked : w150D6Packet0417.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0417_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0417_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0417) 32651735040000000000000 15042969600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0418 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7470, 7502, 7534, 8170, 9480, 10244], 14⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 9, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨98088, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨63612, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨53, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0736 w150MassD6Chunk0736_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351912078851694081013865116212434011264464421262654734504998353448970689183744⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0418_fast : w150D6Packet0418.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0418_checked : w150D6Packet0418.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0418_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0418_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0418) 32651735040000000000000 305971200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0419 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5880, 6360, 7128, 7536, 8136, 8160], 12⟩, [⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 2, 7, 9], ![0, 10, 11, 1, 4, 5], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 5, 6], ![0, 10, 1, 8, 3, 6]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 98⟩], ⟨0, 123540⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 98⟩], ⟨0, 123540⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 98⟩], ⟨0, 173760⟩⟩, [0, 1, 2, 7, 8], [3, 4, 5, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨89064, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 45⟩, ⟨0, 98⟩], ⟨0, 173760⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 89064⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [1, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0737 w150MassD6Chunk0737_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078636014507676659997852174842517930601763955880297493003296480644038656⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0419_fast : w150D6Packet0419.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0419_checked : w150D6Packet0419.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0419_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0419_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0419) 32651735040000000000000 21242880000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0420Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7366, 7916, 8872, 9422, 10164, 10260], 15⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 2, 7, 9], ![0, 10, 11, 8, 3, 6], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 5, 6], ![0, 10, 1, 8, 3, 6], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 5, 6], ![0, 10, 2, 5, 6, 7], ![0, 10, 11, 2, 3, 6], ![0, 10, 11, 2, 6, 7], ![0, 10, 11, 12, 2, 7], ![0, 13, 14, 11, 8, 3], ![0, 13, 10, 1, 8, 3], ![0, 13, 10, 1, 3, 4], ![0, 13, 10, 11, 8, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52860, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52860, 0⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 87336⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 188⟩, ⟨2397, 0⟩, ⟨2209, 0⟩, ⟨0, 204⟩, ⟨2397, 0⟩], ⟨3970152, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨87336, 0⟩⟩, [6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 144252⟩⟩, [6, 7, 8, 9], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 705⟩, ⟨0, 799⟩, ⟨0, 671⟩, ⟨0, 765⟩, ⟨0, 1632⟩], ⟨0, 2749872⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨52860, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨52860, 0⟩⟩, [10, 11, 13], [12, 14]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 45⟩, ⟨0, 49⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩], ⟨141612, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [1, 6, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [6, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [10, 11, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [11, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [12, 13, 14, 14, 14, 15, 15, 15, 15], [13, 14, 14, 14, 15, 15, 15, 15], [14, 14, 14, 15, 15, 15, 15], [13, 16, 15, 15, 15, 15], [16, 15, 15, 15, 15], [15, 15, 15, 15], [17, 17, 17], [18, 19], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317286351912078636014507676659997855097845792592407600363211277299341667658918526976⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_misc : w150D6Packet0420Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_vertices01 : sliceAll w150D6Packet0420Packet.geometry.vertices (fastVertexTest w150D6Packet0420Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_vertices02 : sliceAll w150D6Packet0420Packet.geometry.vertices (fastVertexTest w150D6Packet0420Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_vertices03 : sliceAll w150D6Packet0420Packet.geometry.vertices (fastVertexTest w150D6Packet0420Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_vertices04 : sliceAll w150D6Packet0420Packet.geometry.vertices (fastVertexTest w150D6Packet0420Packet witness150Geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_vertices_all : sliceLedger w150D6Packet0420Packet.geometry.vertices (fastVertexTest w150D6Packet0420Packet witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0420_vertices01, w150D6Packet0420_vertices02, w150D6Packet0420_vertices03, w150D6Packet0420_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_vertices_all_standard : sliceLedger w150D6Packet0420Packet.geometry.vertices (w150D6Packet0420Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0420_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_planes01 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_planes02 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_planes03 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_planes04 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_planes05 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_planes06 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_planes07 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_planes_all : sliceLedger w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0420_planes01, w150D6Packet0420_planes02, w150D6Packet0420_planes03, w150D6Packet0420_planes04, w150D6Packet0420_planes05, w150D6Packet0420_planes06, w150D6Packet0420_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_pairs01 : sliceAll (List.range w150D6Packet0420Packet.geometry.faces.length) w150D6Packet0420Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_pairs02 : sliceAll (List.range w150D6Packet0420Packet.geometry.faces.length) w150D6Packet0420Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_pairs03 : sliceAll (List.range w150D6Packet0420Packet.geometry.faces.length) w150D6Packet0420Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_pairs04 : sliceAll (List.range w150D6Packet0420Packet.geometry.faces.length) w150D6Packet0420Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_pairs05 : sliceAll (List.range w150D6Packet0420Packet.geometry.faces.length) w150D6Packet0420Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_pairs_all : sliceLedger (List.range w150D6Packet0420Packet.geometry.faces.length) w150D6Packet0420Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0420_pairs01, w150D6Packet0420_pairs02, w150D6Packet0420_pairs03, w150D6Packet0420_pairs04, w150D6Packet0420_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_volumes01 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_volumes02 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_volumes03 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_volumes04 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_volumes05 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_volumes06 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_volumes07 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_volumes_all : sliceLedger (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0420_volumes01, w150D6Packet0420_volumes02, w150D6Packet0420_volumes03, w150D6Packet0420_volumes04, w150D6Packet0420_volumes05, w150D6Packet0420_volumes06, w150D6Packet0420_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0420 : List (ChamberPacket 5) := [w150D6Packet0420Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_checked : w150D6Packet0420.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0420_misc w150D6Packet0420_vertices_all_standard w150D6Packet0420_planes_all w150D6Packet0420_pairs_all w150D6Packet0420_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0420_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0420) 32651735040000000000000 42926284800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0421 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5940, 6336, 7080, 7548, 8136, 8160], 12⟩, [⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 6, 4], ![0, 1, 8, 9, 2, 7], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 6, 4], ![0, 10, 1, 8, 3, 6], ![0, 10, 11, 1, 4, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨89160, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨89160, 0⟩⟩, [0, 1, 4], [2, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨38940, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨80040, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 38940⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨80040, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [1, 3, 3, 3, 3], [3, 3, 3, 3], [0, 2, 5], [2, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317286351912078636014507676659997855097132168746054620581138459343145595277815054336⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0421_fast : w150D6Packet0421.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0421_checked : w150D6Packet0421.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0421_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0421_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0421) 32651735040000000000000 19943424000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0422 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5062, 5094, 6082, 6114, 6776, 6872], 10⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 4, 8, 9], ![0, 6, 3, 4, 5, 9], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 109776⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351912078636014507676659997855097890394082804659074193148279428161388524077056⟩,
  ⟨⟨⟨![3332, 3348, 3356, 3372, 4064, 4128], 6⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317286351912078636014507676659997855097890568307375873557579124673773600141807190016⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0422_fast : w150D6Packet0422.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0422_checked : w150D6Packet0422.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0422_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0422_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0422) 32651735040000000000000 903168000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0423 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5070, 5134, 6106, 6122, 6776, 6792], 10⟩, [⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 7, 8], ![0, 1, 3, 4, 7, 8], ![0, 1, 3, 4, 8, 5], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨98, 0⟩], ⟨173760, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨86832, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 94⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 139284⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 94⟩, ⟨0, 0⟩, ⟨0, 98⟩], ⟨0, 173760⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317286351912075185141334281378104134796911379417875538401394212299725715218532139008⟩,
  ⟨⟨⟨![5086, 5118, 6090, 6122, 6776, 6808], 10⟩, [⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 4, 8, 9], ![0, 6, 3, 4, 9, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨81960, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 96⟩], ⟨0, 170160⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317286351912075185141334281378104137719914654079681374808725192106064086396806627328⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0423_fast : w150D6Packet0423.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0423_checked : w150D6Packet0423.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0423_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0423_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0423) 32651735040000000000000 1762099200 = true := by decide +kernel

end Goldbach.DS7.Finite

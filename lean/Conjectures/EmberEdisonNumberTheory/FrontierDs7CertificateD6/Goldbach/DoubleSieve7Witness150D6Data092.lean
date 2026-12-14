import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data045

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data092 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0555 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5500, 5600, 7948, 7976, 8080, 8096], 12⟩, [⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 4], ![0, 1, 8, 2, 5, 9], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 8, 4, 5], ![0, 10, 1, 8, 5, 9], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 7860⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [1, 1, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨76, by decide⟩],
    161390602950985656588226396359347413913090376270217135064959412186275461611882710519076397014084378839096720812039733248⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0555_fast : w150D6Packet0555.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0555_checked : w150D6Packet0555.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0555_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0555_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0555) 32651735040000000000000 60364800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0556 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5508, 5556, 7956, 8004, 8076, 8100], 12⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 4], ![0, 1, 8, 2, 5, 9], ![0, 10, 11, 8, 7, 4], ![0, 10, 1, 6, 3, 4], ![0, 10, 1, 6, 7, 4], ![0, 10, 1, 8, 7, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3372, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4260⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [1, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨6060, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 9660⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨86, by decide⟩],
    161390602950985656588226396359347413913090376270217135064959412186275464534885985180882233421415358645435091990314221568⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0556_fast : w150D6Packet0556.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0556_checked : w150D6Packet0556.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0556_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0556_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0556) 32651735040000000000000 23500800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0557 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6424, 6456, 9272, 9368, 9432, 9448], 14⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![456, 456, 664, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 8, 9, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 2, 3, 7], ![0, 10, 11, 1, 2, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 3, 6, 7], ![0, 10, 12, 2, 4, 5], ![0, 10, 13, 2, 6, 5], ![0, 10, 13, 2, 6, 7], ![0, 10, 13, 11, 2, 7], ![0, 10, 13, 12, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨684, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1344, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4512⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7860⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7860⟩⟩, [6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 660⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩], ⟨6540, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7200, 0⟩⟩, [10, 11, 14], [12, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6516⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 6492⟩⟩, [10, 11, 12], [14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨12, 0⟩⟩, [13], [14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨8544, 0⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 6528⟩⟩, [14, 15], [17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 7872⟩⟩, [16], [17]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [6, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 8, 9, 9, 9, 9, 9, 9, 9, 9], [10, 8, 9, 9, 9, 9, 9, 9, 9, 9], [8, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9], [11, 12, 13, 14, 14, 14, 14], [12, 13, 14, 14, 14, 14], [13, 14, 14, 14, 14], [15, 15, 15, 15], [12, 16, 17], [16, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨15, by decide⟩],
    161390602950985656588226396359347413913090376270217135064959412186275464534172361334529253639342540689239019609210748928⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0557_fast : w150D6Packet0557.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0557_checked : w150D6Packet0557.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0557_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0557_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0557) 32651735040000000000000 39628800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0558 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4606, 4614, 6646, 6654, 6728, 6752], 10⟩, [⟨![456, 456, 670, 670, 672, 676], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨9660, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨888, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨20, by decide⟩],
    161390602950985656588226396359347413913090376270217135064959412186275464534930586671279292132397229625521585719919771648⟩,
  ⟨⟨⟨![4576, 4660, 6616, 6632, 6740, 6776], 10⟩, [⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 5, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨912, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨25, by decide⟩],
    161390602950985656588226396359347413912616091872701087928504465431679875941315716661885933263778760575000308633034555392⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0558_fast : w150D6Packet0558.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0558_checked : w150D6Packet0558.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0558_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0558_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0558) 32651735040000000000000 39513600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0559 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5952, 6008, 8604, 8660, 8756, 8820], 13⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 5, 8], ![0, 9, 2, 3, 4, 5], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 6, 3, 4], ![0, 10, 1, 6, 7, 4], ![0, 10, 9, 2, 3, 4], ![0, 10, 11, 6, 3, 4], ![0, 10, 11, 6, 7, 4], ![0, 10, 11, 12, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1124⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4512, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3152⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [5, 8], [6, 7, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [5, 6, 7], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3372, 0⟩⟩, [5, 6, 7], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [6, 9], [7, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2712, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 8, 8, 8], [9, 7, 8, 8, 8], [7, 8, 8, 8], [6, 6, 6], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨37, by decide⟩],
    161390602950985656588226396359347413912616091872701087928504465431679878864318991323691769671109740381338679811309043712⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0559_fast : w150D6Packet0559.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0559_checked : w150D6Packet0559.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0559_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0559_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0559) 32651735040000000000000 73728000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0560 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5950, 5970, 8600, 8704, 8768, 8808], 13⟩, [⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 664, 672, 676, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 4, 7], ![0, 1, 3, 4, 5, 8], ![0, 9, 1, 2, 6, 7], ![0, 10, 1, 3, 6, 7], ![0, 10, 1, 3, 4, 7], ![0, 10, 1, 3, 4, 8], ![0, 10, 9, 1, 6, 7], ![0, 10, 11, 1, 4, 7], ![0, 10, 11, 1, 4, 8], ![0, 10, 11, 12, 1, 8], ![0, 10, 11, 9, 1, 7]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3372, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1352, 0⟩⟩, [0, 1, 2, 5, 6, 9], [3, 7, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 5, 6, 7], [4, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4724, 0⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2916⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3596, 0⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1808, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4064, 0⟩⟩, [5, 6, 7], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2936, 0⟩⟩, [8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨2696, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 680⟩⟩, [9, 10], [12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2024⟩⟩, [11], [12]⟩]⟩,
    [[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 2, 7, 7, 7, 7], [1, 2, 7, 7, 7, 7], [2, 7, 7, 7, 7], [8, 8, 8, 8], [1, 9, 10], [9, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨50, by decide⟩],
    161390602950985656588226396359347413912616091872701087928504465431679878863605367477338789889036922425142607430205571072⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0560_fast : w150D6Packet0560.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0560_checked : w150D6Packet0560.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0560_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0560_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0560) 32651735040000000000000 29721600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0561 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6418, 6446, 9274, 9302, 9428, 9532], 14⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 670, 670, 672, 676], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 6, 8, 7], ![0, 1, 2, 3, 9, 7], ![0, 1, 2, 10, 8, 7], ![0, 1, 2, 10, 9, 7], ![0, 11, 2, 3, 4, 5], ![0, 12, 2, 3, 9, 7], ![0, 12, 2, 10, 8, 7], ![0, 12, 2, 10, 9, 7], ![0, 12, 13, 3, 9, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0, 1], [2, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 684⟩⟩, [1, 2, 4], [3, 5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [5, 9], [6, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 4⟩], ⟨0, 456⟩⟩, [7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [8, 9, 10], [11]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 3, 3, 3, 3], [1, 4, 5, 5, 5, 2, 3, 3, 3, 3], [4, 5, 5, 5, 2, 3, 3, 3, 3], [5, 5, 5, 2, 3, 3, 3, 3], [4, 4, 2, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [7, 7, 7, 7], [8, 8, 9], [6, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨62, by decide⟩],
    161390602950985656588226396359347413912616091872701087928504465431679878864363592814088828382091611361425173540914593792⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0561_fast : w150D6Packet0561.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0561_checked : w150D6Packet0561.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0561_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0561_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0561) 32651735040000000000000 94579200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0562 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2744, 2776, 3968, 3976, 4064, 4072], 6⟩, [⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨63, by decide⟩],
    161390602950985656588226396359331499569050978700152115696563767164796661344490201534927838416518179471095907565017497600⟩,
  ⟨⟨⟨![2744, 2760, 3968, 3984, 4064, 4080], 6⟩, [⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨64, by decide⟩],
    161390602950985656588226396359331499569050978700152115696563767164796664267493476196733674823849159277434278743291985920⟩,
  ⟨⟨⟨![4570, 4582, 6612, 6684, 6770, 6782], 10⟩, [⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 456, 664, 672, 676, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2256⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2256⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨69, by decide⟩],
    161390602950985656588226396359331499569050978700152115696563767164796664266779852350380695041776341321238206362188513280⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0562_fast : w150D6Packet0562.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0562_checked : w150D6Packet0562.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0562_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0562_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0562) 32651735040000000000000 44121600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0563 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2744, 2752, 3968, 3976, 4064, 4096], 6⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨70, by decide⟩],
    161390602950985656588226396359331499569050978700152115696563767164796664267538077687130733534831030257520772472897536000⟩,
  ⟨⟨⟨![4572, 4596, 6624, 6724, 6736, 6748], 10⟩, [⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 456, 664, 672, 676, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 8, 1, 3, 4, 5], ![0, 8, 1, 3, 6, 5], ![0, 8, 9, 1, 6, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7200, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8112⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨7200, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨76, by decide⟩],
    161390602950985656588225328365829453458049178759364050288902110834014286207787387813725342529479650368964008128167280640⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0563_fast : w150D6Packet0563.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0563_checked : w150D6Packet0563.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0563_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0563_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0563) 32651735040000000000000 20505600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0564 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4110, 4122, 5952, 6052, 6068, 6096], 9⟩, [⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 456, 664, 672, 676, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 8, 1, 2, 6, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 660⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨80, by decide⟩],
    161390602950985656588225328365829453457574894361848003152447164079418700537220393956534878779174032104867595949162102784⟩,
  ⟨⟨⟨![2738, 2742, 3964, 4036, 4058, 4062], 6⟩, [⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 456, 664, 672, 676, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨81, by decide⟩],
    161390602950985656588225328365813539114009781189299030920506465812535485940394878829576783931913451000963194881145044992⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0564_fast : w150D6Packet0564.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0564_checked : w150D6Packet0564.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0564_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0564_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0564) 32651735040000000000000 3571200 = true := by decide +kernel

end Goldbach.DS7.Finite

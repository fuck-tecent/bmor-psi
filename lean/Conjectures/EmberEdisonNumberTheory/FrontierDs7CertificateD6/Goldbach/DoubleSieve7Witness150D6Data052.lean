import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data023
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data024

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data052 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0082 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8969, 9626, 10070, 11372, 11624, 13139], 18⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 11, 2, 4, 5], ![0, 1, 11, 2, 7, 5], ![0, 1, 11, 10, 4, 5], ![0, 1, 11, 9, 7, 5], ![0, 1, 11, 9, 10, 5], ![0, 2, 7, 6, 5, 12], ![0, 2, 3, 4, 5, 12], ![0, 2, 3, 4, 13, 12], ![0, 2, 3, 6, 5, 12]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12276⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 221⟩, ⟨0, 104⟩, ⟨0, 52⟩, ⟨0, 221⟩, ⟨0, 357⟩], ⟨0, 569304⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 30600⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30600, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 23⟩], ⟨0, 27456⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 12276⟩⟩, [4, 9], [5, 10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 25⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 63612⟩⟩, [6, 7], [9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2232⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨42876, 0⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨11, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨42876, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 42876⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4], [5, 5, 6, 6, 6, 6, 6, 4, 4, 4, 4], [7, 6, 6, 6, 6, 6, 4, 4, 4, 4], [6, 6, 6, 6, 6, 4, 4, 4, 4], [0, 8, 9, 9, 4, 4, 4, 4], [8, 9, 9, 4, 4, 4, 4], [10, 10, 4, 4, 4, 4], [7, 4, 4, 4, 4], [4, 4, 4, 4], [11, 11, 11], [12, 13], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722242144119921657317665901733298714611745094638159653391190725351252323963919925248⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0082_fast : w150D6Packet0082.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0082_checked : w150D6Packet0082.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0082_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0082_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0082) 32651735040000000000000 1763516590560 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0083 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8304, 8518, 8946, 10272, 10464, 11096], 16⟩, [⟨![1604, 1604, 1604, 1980, 1980, 2028], 3⟩, ⟨![524, 524, 524, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![558, 558, 558, 625, 625, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 10, 6, 7, 8, 9], ![0, 10, 11, 7, 8, 9], ![0, 10, 11, 12, 8, 9], ![0, 10, 11, 12, 13, 9]], [
      ⟨⟨![⟨17, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨21252, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨81804, 0⟩⟩, [0], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨533, 0⟩, ⟨533, 0⟩, ⟨0, 312⟩, ⟨1082, 0⟩], ⟨1196316, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨108756, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨533, 0⟩, ⟨533, 0⟩, ⟨385, 0⟩, ⟨385, 0⟩], ⟨1196316, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨615, 0⟩, ⟨451, 0⟩, ⟨385, 0⟩, ⟨385, 0⟩], ⟨1196316, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨114036, 0⟩⟩, [5], [6, 7, 8]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨114036, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨43, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨114036, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 6, 6], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0107 w150MassD6Chunk0107_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722242144119921657317665901733298714611031470791806673609117907395056251582816452608⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0083_fast : w150D6Packet0083.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0083_checked : w150D6Packet0083.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0083_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0083_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0083) 32651735040000000000000 880145788800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0084Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12098, 12533, 13616, 14903, 15329, 17921], 24⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 4], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 10, 3, 4], ![0, 1, 10, 3, 7, 4], ![0, 1, 10, 11, 7, 4], ![0, 12, 13, 14, 15, 16], ![0, 17, 1, 2, 3, 6], ![0, 17, 1, 2, 3, 7], ![0, 17, 1, 8, 3, 6], ![0, 17, 1, 8, 10, 3], ![0, 17, 1, 10, 3, 7], ![0, 17, 1, 10, 11, 7], ![0, 17, 14, 2, 3, 6], ![0, 17, 14, 2, 3, 7], ![0, 17, 14, 18, 3, 6], ![0, 17, 14, 18, 3, 7], ![0, 17, 14, 18, 16, 7], ![0, 17, 14, 18, 15, 16], ![0, 17, 19, 1, 2, 7], ![0, 17, 19, 1, 11, 7], ![0, 17, 19, 14, 2, 7], ![0, 17, 19, 14, 16, 7], ![0, 17, 19, 13, 14, 16], ![0, 17, 13, 14, 15, 16]], [
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩], ⟨0, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 11⟩, ⟨0, 23⟩], ⟨0, 30600⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨42876, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 4932⟩⟩, [0, 1, 2], [7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15], [9, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 42876⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [3], [6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 28368⟩⟩, [3, 4, 5, 6, 12, 13], [7, 8, 14, 15]⟩,
      ⟨⟨![⟨143, 0⟩, ⟨0, 299⟩, ⟨0, 78⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 257256⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 23904⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 4932⟩⟩, [7, 14], [8, 15]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨61020, 0⟩⟩, [9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 39⟩, ⟨0, 63⟩], ⟨0, 91800⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨247, 0⟩, ⟨78, 0⟩, ⟨221, 0⟩, ⟨357, 0⟩], ⟨569304, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨399, 0⟩, ⟨126, 0⟩, ⟨221, 0⟩, ⟨357, 0⟩], ⟨622872, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 30600⟩⟩, [10, 11, 12, 13, 14, 15], [22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩], ⟨9432, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 247⟩, ⟨0, 78⟩, ⟨0, 221⟩, ⟨34, 0⟩], ⟨0, 311244⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨0, 271⟩, ⟨0, 76⟩, ⟨0, 24⟩, ⟨0, 323⟩, ⟨0, 68⟩], ⟨0, 432132⟩⟩, [16, 17], [19, 20, 21]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [16, 17, 18, 19, 20, 21], [22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 20148⟩⟩, [16, 17, 18, 19, 20, 21], [27]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 17148⟩⟩, [18], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 247⟩, ⟨0, 52⟩, ⟨0, 0⟩, ⟨0, 299⟩, ⟨0, 92⟩], ⟨0, 394404⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 169⟩, ⟨0, 52⟩, ⟨0, 0⟩, ⟨0, 221⟩, ⟨0, 68⟩], ⟨0, 291516⟩⟩, [19], [21]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 8⟩], ⟨0, 34296⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨36, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨25668, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 36⟩, ⟨0, 23⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 63612⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 51⟩, ⟨0, 25⟩, ⟨0, 68⟩, ⟨0, 0⟩], ⟨0, 103788⟩⟩, [22, 23], [26]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 43⟩, ⟨9, 0⟩], ⟨0, 61020⟩⟩, [22, 23, 24, 25, 26], [27]⟩,
      ⟨⟨![⟨0, 339⟩, ⟨0, 144⟩, ⟨0, 92⟩, ⟨0, 391⟩, ⟨0, 0⟩], ⟨0, 539028⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 46872⟩⟩, [24, 25], [26]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 8, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 10, 8, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 8, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 14, 14, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 4], [14, 14, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 4], [18, 8, 8, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 4], [8, 8, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 4], [11, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 4], [16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 4], [19, 20, 21, 21, 21, 22, 22, 22, 22, 22, 23], [20, 21, 21, 21, 22, 22, 22, 22, 22, 23], [24, 24, 24, 22, 22, 22, 22, 22, 23], [25, 26, 22, 22, 22, 22, 22, 23], [27, 22, 22, 22, 22, 22, 23], [22, 22, 22, 22, 22, 23], [28, 29, 29, 30, 31], [29, 29, 30, 31], [32, 33, 31], [33, 31], [31], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0109 w150MassD6Chunk0109_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0109 w150MassD6Chunk0109_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0109 w150MassD6Chunk0109_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0109 w150MassD6Chunk0109_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0109 w150MassD6Chunk0109_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0110 w150MassD6Chunk0110_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0110 w150MassD6Chunk0110_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0110 w150MassD6Chunk0110_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0110 w150MassD6Chunk0110_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0110 w150MassD6Chunk0110_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0111 w150MassD6Chunk0111_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0111 w150MassD6Chunk0111_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0111 w150MassD6Chunk0111_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0111 w150MassD6Chunk0111_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0111 w150MassD6Chunk0111_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0112 w150MassD6Chunk0112_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0112 w150MassD6Chunk0112_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0112 w150MassD6Chunk0112_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0112 w150MassD6Chunk0112_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0112 w150MassD6Chunk0112_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921657317665901733298714611789696128556712102172596331338817693525475328⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_misc : w150D6Packet0084Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_vertices01 : sliceAll w150D6Packet0084Packet.geometry.vertices (fastVertexTest w150D6Packet0084Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_vertices02 : sliceAll w150D6Packet0084Packet.geometry.vertices (fastVertexTest w150D6Packet0084Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_vertices03 : sliceAll w150D6Packet0084Packet.geometry.vertices (fastVertexTest w150D6Packet0084Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_vertices04 : sliceAll w150D6Packet0084Packet.geometry.vertices (fastVertexTest w150D6Packet0084Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_vertices05 : sliceAll w150D6Packet0084Packet.geometry.vertices (fastVertexTest w150D6Packet0084Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_vertices_all : sliceLedger w150D6Packet0084Packet.geometry.vertices (fastVertexTest w150D6Packet0084Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0084_vertices01, w150D6Packet0084_vertices02, w150D6Packet0084_vertices03, w150D6Packet0084_vertices04, w150D6Packet0084_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_vertices_all_standard : sliceLedger w150D6Packet0084Packet.geometry.vertices (w150D6Packet0084Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0084_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes01 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes02 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes03 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes04 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes05 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes06 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes07 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes08 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes09 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes10 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes11 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes12 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 33 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_planes_all : sliceLedger w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0084_planes01, w150D6Packet0084_planes02, w150D6Packet0084_planes03, w150D6Packet0084_planes04, w150D6Packet0084_planes05, w150D6Packet0084_planes06, w150D6Packet0084_planes07, w150D6Packet0084_planes08, w150D6Packet0084_planes09, w150D6Packet0084_planes10, w150D6Packet0084_planes11, w150D6Packet0084_planes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_pairs01 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_pairs02 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_pairs03 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_pairs04 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_pairs05 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_pairs06 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_pairs07 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_pairs_all : sliceLedger (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0084_pairs01, w150D6Packet0084_pairs02, w150D6Packet0084_pairs03, w150D6Packet0084_pairs04, w150D6Packet0084_pairs05, w150D6Packet0084_pairs06, w150D6Packet0084_pairs07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_volumes01 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_volumes02 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_volumes03 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_volumes04 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_volumes05 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_volumes06 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_volumes07 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_volumes08 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_volumes09 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_volumes10 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_volumes_all : sliceLedger (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0084_volumes01, w150D6Packet0084_volumes02, w150D6Packet0084_volumes03, w150D6Packet0084_volumes04, w150D6Packet0084_volumes05, w150D6Packet0084_volumes06, w150D6Packet0084_volumes07, w150D6Packet0084_volumes08, w150D6Packet0084_volumes09, w150D6Packet0084_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0084 : List (ChamberPacket 5) := [w150D6Packet0084Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_checked : w150D6Packet0084.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0084_misc w150D6Packet0084_vertices_all_standard w150D6Packet0084_planes_all w150D6Packet0084_pairs_all w150D6Packet0084_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0084_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0084) 32651735040000000000000 2405358089280 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0085Packet : ChamberPacket 5 :=
  ⟨⟨⟨![15035, 15557, 15953, 17539, 18217, 22099], 29⟩, [⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![524, 524, 524, 621, 621, 786], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 8], ![0, 1, 2, 3, 4, 9], ![0, 1, 2, 3, 9, 8], ![0, 1, 2, 3, 7, 8], ![0, 1, 10, 3, 4, 5], ![0, 1, 10, 3, 4, 9], ![0, 1, 10, 3, 9, 8], ![0, 1, 10, 3, 7, 8], ![0, 1, 10, 11, 9, 8], ![0, 1, 10, 12, 7, 8], ![0, 1, 10, 12, 11, 8], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 7, 8], ![0, 13, 2, 3, 4, 9], ![0, 13, 2, 3, 9, 8], ![0, 13, 2, 3, 7, 8], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 15, 3, 4], ![0, 13, 14, 15, 16, 4], ![0, 13, 15, 3, 4, 9], ![0, 13, 15, 3, 9, 8], ![0, 13, 15, 3, 7, 8], ![0, 13, 15, 16, 4, 9], ![0, 13, 15, 16, 17, 9], ![0, 13, 15, 18, 9, 8], ![0, 13, 15, 18, 17, 9], ![0, 13, 15, 18, 19, 8], ![0, 13, 15, 19, 7, 8], ![0, 13, 19, 6, 7, 8], ![0, 20, 10, 3, 4, 5], ![0, 20, 14, 3, 4, 5], ![0, 20, 14, 15, 3, 4], ![0, 20, 14, 15, 16, 4], ![0, 20, 10, 3, 4, 9], ![0, 20, 10, 3, 9, 8], ![0, 20, 10, 3, 7, 8], ![0, 20, 10, 11, 9, 8], ![0, 20, 10, 12, 7, 8], ![0, 20, 10, 12, 11, 8], ![0, 20, 15, 3, 4, 9], ![0, 20, 15, 3, 9, 8], ![0, 20, 15, 3, 7, 8], ![0, 20, 15, 16, 4, 9], ![0, 20, 15, 16, 17, 9], ![0, 20, 15, 18, 9, 8], ![0, 20, 15, 18, 17, 9], ![0, 20, 15, 18, 19, 8], ![0, 20, 15, 19, 7, 8], ![0, 20, 21, 12, 7, 8], ![0, 20, 21, 12, 11, 8], ![0, 20, 21, 19, 7, 8], ![0, 20, 21, 22, 11, 8], ![0, 20, 21, 22, 19, 8], ![0, 20, 21, 22, 23, 11], ![0, 20, 22, 11, 9, 8], ![0, 20, 22, 18, 9, 8], ![0, 20, 22, 18, 17, 9], ![0, 20, 22, 18, 19, 8], ![0, 20, 22, 23, 11, 9], ![0, 20, 22, 23, 17, 9]], [
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨26, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨0, 0⟩⟩, [0, 12], [1, 13]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩], ⟨0, 0⟩⟩, [0, 12], [2, 3, 4, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 48⟩, ⟨0, 39⟩, ⟨0, 5⟩], ⟨0, 61908⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 25⟩, ⟨0, 54⟩, ⟨0, 63⟩, ⟨0, 29⟩], ⟨0, 129444⟩⟩, [0, 1, 2, 3, 4], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3372, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨34800, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 15828⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨17, 0⟩], ⟨0, 0⟩⟩, [1, 13], [2, 3, 4, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 0⟩⟩, [2, 14], [3, 15]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 111⟩, ⟨85, 0⟩, ⟨34, 0⟩, ⟨0, 34⟩], ⟨0, 0⟩⟩, [2, 14], [4, 16]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 105⟩, ⟨40, 0⟩, ⟨16, 0⟩, ⟨0, 16⟩], ⟨0, 0⟩⟩, [3, 15], [4, 16]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 39⟩, ⟨0, 29⟩], ⟨0, 95676⟩⟩, [5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1003⟩, ⟨0, 860⟩, ⟨0, 483⟩, ⟨0, 897⟩, ⟨0, 667⟩], ⟨0, 2200548⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 643⟩, ⟨0, 734⟩, ⟨0, 357⟩, ⟨0, 663⟩, ⟨0, 493⟩], ⟨0, 1626492⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨0, 1003⟩, ⟨0, 425⟩, ⟨0, 918⟩, ⟨0, 897⟩, ⟨0, 667⟩], ⟨0, 2200548⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 643⟩, ⟨0, 473⟩, ⟨0, 618⟩, ⟨0, 663⟩, ⟨0, 493⟩], ⟨0, 1626492⟩⟩, [6, 7, 8], [10, 11]⟩,
      ⟨⟨![⟨0, 103⟩, ⟨0, 545⟩, ⟨0, 168⟩, ⟨0, 312⟩, ⟨0, 232⟩], ⟨0, 765408⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 39⟩, ⟨0, 29⟩], ⟨0, 95676⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [10, 38, 49], [11, 39, 50]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨17, 0⟩], ⟨12276, 0⟩⟩, [12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨38, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩], ⟨25668, 0⟩⟩, [12, 13, 14, 15, 16], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [12, 13, 14, 15, 16, 49, 50], [29, 51]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 15780⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22572⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [17, 31], [18, 19, 32, 33]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨2232, 0⟩⟩, [17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨0, 5022⟩⟩, [17, 18, 19], [29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [18, 32], [19, 33]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 273⟩, ⟨391, 0⟩, ⟨92, 0⟩, ⟨0, 92⟩], ⟨51336, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨0, 273⟩, ⟨289, 0⟩, ⟨68, 0⟩, ⟨0, 68⟩], ⟨37944, 0⟩⟩, [20], [22]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨399, 0⟩, ⟨0, 163⟩, ⟨0, 68⟩, ⟨68, 0⟩], ⟨102672, 0⟩⟩, [20, 21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨38, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨25668, 0⟩⟩, [20, 21, 22, 23], [24, 25, 26, 27]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 42⟩, ⟨239, 0⟩, ⟨34, 0⟩, ⟨0, 34⟩], ⟨124434, 0⟩⟩, [20, 21, 22], [28]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨0, 13950⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 28], [29]⟩,
      ⟨⟨![⟨169, 0⟩, ⟨0, 273⟩, ⟨136, 0⟩, ⟨32, 0⟩, ⟨0, 32⟩], ⟨17856, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨0, 357⟩, ⟨205, 0⟩, ⟨68, 0⟩, ⟨0, 68⟩], ⟨0, 55800⟩⟩, [23, 24], [28]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨36, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨25668, 0⟩⟩, [25, 45, 56], [26, 46, 57]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 8928⟩⟩, [25, 45, 52, 56], [27, 47, 53, 58]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 105⟩, ⟨0, 85⟩, ⟨0, 6⟩, ⟨6, 0⟩], ⟨0, 69750⟩⟩, [25, 26, 27], [28]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 51⟩, ⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 27900⟩⟩, [26, 46, 57], [27, 47, 58]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨60, 0⟩, ⟨315, 0⟩, ⟨255, 0⟩, ⟨34, 0⟩], ⟨407460, 0⟩⟩, [30], [31, 32, 33]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 18060⟩⟩, [30, 31, 32, 33], [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]⟩,
      ⟨⟨![⟨0, 319⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 345⟩, ⟨0, 46⟩], ⟨0, 415380⟩⟩, [34, 40], [35, 41]⟩,
      ⟨⟨![⟨0, 229⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 255⟩, ⟨0, 34⟩], ⟨0, 307020⟩⟩, [34, 40], [36, 42]⟩,
      ⟨⟨![⟨0, 319⟩, ⟨4, 0⟩, ⟨0, 30⟩, ⟨0, 345⟩, ⟨0, 46⟩], ⟨0, 415380⟩⟩, [34, 35, 36], [37]⟩,
      ⟨⟨![⟨0, 229⟩, ⟨0, 8⟩, ⟨0, 18⟩, ⟨0, 255⟩, ⟨0, 34⟩], ⟨0, 307020⟩⟩, [34, 35, 36], [38, 39]⟩,
      ⟨⟨![⟨229, 0⟩, ⟨8, 0⟩, ⟨42, 0⟩, ⟨255, 0⟩, ⟨34, 0⟩], ⟨320412, 0⟩⟩, [34, 35, 36, 37, 38, 39], [40, 41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 229⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 255⟩, ⟨0, 34⟩], ⟨0, 301440⟩⟩, [34, 35, 36, 37, 38, 39], [49, 50, 51, 52, 53, 54]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 15828⟩⟩, [34, 35, 36, 37, 38, 39, 40, 41, 42, 43], [44, 45, 46, 47, 55, 56, 57, 58, 59, 60]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 8⟩], ⟨0, 72240⟩⟩, [35, 41], [36, 42]⟩,
      ⟨⟨![⟨0, 383⟩, ⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 435⟩, ⟨0, 58⟩], ⟨0, 523740⟩⟩, [37], [38, 39]⟩,
      ⟨⟨![⟨229, 0⟩, ⟨38, 0⟩, ⟨12, 0⟩, ⟨255, 0⟩, ⟨34, 0⟩], ⟨320412, 0⟩⟩, [40, 41, 42], [43, 44]⟩,
      ⟨⟨![⟨0, 229⟩, ⟨0, 8⟩, ⟨18, 0⟩, ⟨0, 255⟩, ⟨0, 34⟩], ⟨0, 286932⟩⟩, [40, 41, 42], [48]⟩,
      ⟨⟨![⟨0, 229⟩, ⟨0, 8⟩, ⟨0, 34⟩, ⟨0, 255⟩, ⟨0, 34⟩], ⟨0, 315948⟩⟩, [40, 41, 42, 43, 44, 45, 46, 47, 48], [49, 50, 51, 52, 53, 54]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨0, 0⟩, ⟨0, 34⟩, ⟨0, 315⟩, ⟨0, 42⟩], ⟨0, 383724⟩⟩, [40, 41, 42, 43, 44, 45, 46, 47, 48], [55, 56, 57, 58, 59, 60]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨0, 30⟩, ⟨0, 4⟩, ⟨0, 315⟩, ⟨0, 42⟩], ⟨0, 383724⟩⟩, [43, 44], [45, 46, 47]⟩,
      ⟨⟨![⟨0, 229⟩, ⟨0, 34⟩, ⟨0, 8⟩, ⟨0, 255⟩, ⟨0, 34⟩], ⟨0, 315948⟩⟩, [43, 44], [48]⟩,
      ⟨⟨![⟨161, 0⟩, ⟨0, 60⟩, ⟨0, 34⟩, ⟨135, 0⟩, ⟨18, 0⟩], ⟨124596, 0⟩⟩, [45, 46, 47], [48]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨16182, 0⟩⟩, [49, 50], [52, 53, 54]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨4, 0⟩], ⟨47838, 0⟩⟩, [49, 50, 51, 52, 53, 54], [55, 56, 57, 58, 59, 60]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨13950, 0⟩⟩, [51], [52, 53, 54]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨32364, 0⟩⟩, [52], [54]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨51, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨27900, 0⟩⟩, [53], [54]⟩,
      ⟨⟨![⟨731, 0⟩, ⟨153, 0⟩, ⟨374, 0⟩, ⟨900, 0⟩, ⟨120, 0⟩], ⟨1283364, 0⟩⟩, [55], [56, 57, 58]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 60⟩, ⟨0, 8⟩], ⟨0, 63312⟩⟩, [55], [59, 60]⟩,
      ⟨⟨![⟨0, 1156⟩, ⟨153, 0⟩, ⟨0, 289⟩, ⟨0, 1260⟩, ⟨0, 168⟩], ⟨0, 1534896⟩⟩, [56, 57, 58], [59, 60]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨60, 0⟩, ⟨8, 0⟩], ⟨114648, 0⟩⟩, [59], [60]⟩]⟩,
    [[0, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 7, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 9, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 11, 11, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 13, 14, 15, 15, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [16, 14, 15, 15, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [14, 15, 15, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [17, 17, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [18, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 1, 1, 1, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [7, 7, 7, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [8, 9, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [10, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [27, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [28, 29, 30, 30, 31, 31, 31, 32, 33, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [34, 30, 30, 31, 31, 31, 32, 33, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [30, 30, 31, 31, 31, 32, 33, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [31, 35, 35, 35, 36, 33, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [35, 35, 35, 36, 33, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [37, 38, 39, 33, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [40, 39, 33, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [39, 33, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [33, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42], [24, 24, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42], [27, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42], [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42], [43, 44, 45, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49], [50, 45, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49], [45, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49], [51, 51, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49], [18, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49], [47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49], [43, 44, 52, 52, 49, 49, 49, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [50, 52, 52, 49, 49, 49, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [52, 52, 49, 49, 49, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [49, 56, 56, 56, 57, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [56, 56, 56, 57, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [37, 38, 58, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [40, 58, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [58, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [18, 21, 59, 59, 59, 60, 60, 60, 60, 60, 60], [21, 59, 59, 59, 60, 60, 60, 60, 60, 60], [61, 61, 61, 60, 60, 60, 60, 60, 60], [38, 62, 60, 60, 60, 60, 60, 60], [63, 60, 60, 60, 60, 60, 60], [60, 60, 60, 60, 60, 60], [64, 64, 64, 65, 65], [37, 38, 66, 66], [40, 66, 66], [66, 66], [67], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0114 w150MassD6Chunk0114_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0115 w150MassD6Chunk0115_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0115 w150MassD6Chunk0115_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0115 w150MassD6Chunk0115_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0115 w150MassD6Chunk0115_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0115 w150MassD6Chunk0115_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0115 w150MassD6Chunk0115_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0115 w150MassD6Chunk0115_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0115 w150MassD6Chunk0115_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0115 w150MassD6Chunk0115_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0115 w150MassD6Chunk0115_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0115 w150MassD6Chunk0115_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0116 w150MassD6Chunk0116_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0116 w150MassD6Chunk0116_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0116 w150MassD6Chunk0116_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0116 w150MassD6Chunk0116_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0116 w150MassD6Chunk0116_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0116 w150MassD6Chunk0116_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0116 w150MassD6Chunk0116_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0116 w150MassD6Chunk0116_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0116 w150MassD6Chunk0116_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0116 w150MassD6Chunk0116_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0116 w150MassD6Chunk0116_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0117 w150MassD6Chunk0117_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0117 w150MassD6Chunk0117_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0117 w150MassD6Chunk0117_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0117 w150MassD6Chunk0117_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0117 w150MassD6Chunk0117_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0117 w150MassD6Chunk0117_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0117 w150MassD6Chunk0117_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0117 w150MassD6Chunk0117_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0117 w150MassD6Chunk0117_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0117 w150MassD6Chunk0117_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0117 w150MassD6Chunk0117_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0118 w150MassD6Chunk0118_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0118 w150MassD6Chunk0118_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0118 w150MassD6Chunk0118_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0118 w150MassD6Chunk0118_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0118 w150MassD6Chunk0118_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0118 w150MassD6Chunk0118_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0118 w150MassD6Chunk0118_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0118 w150MassD6Chunk0118_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0118 w150MassD6Chunk0118_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0118 w150MassD6Chunk0118_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0118 w150MassD6Chunk0118_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722242144119921657317665901733298714611789870353127926585558572725684256446808588288⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0086 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7808, 9040, 9712, 10088, 10112, 10840], 16⟩, [⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 3], ![0, 1, 2, 6, 3, 4], ![0, 1, 8, 6, 7, 3], ![0, 1, 8, 6, 3, 4], ![0, 1, 8, 9, 7, 3], ![0, 10, 11, 1, 2, 5], ![0, 10, 1, 2, 4, 5], ![0, 10, 1, 2, 6, 4], ![0, 10, 1, 8, 6, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 4⟩, ⟨0, 39⟩], ⟨0, 81864⟩⟩, [0, 7], [1, 2, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 42540⟩⟩, [0, 1, 2, 7, 8], [3, 4, 5, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨81864, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨39, 0⟩], ⟨81864, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 81864⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722242144119921441638092551973976883579259596147729581471371533015632222227949158400⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0086_fast : w150D6Packet0086.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0086_checked : w150D6Packet0086.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0086_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0086_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0086) 32651735040000000000000 10844160000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0087 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6990, 7884, 8384, 8682, 8964, 9496], 14⟩, [⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 5, 6], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 8, 9, 4], ![0, 10, 11, 2, 3, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨39, 0⟩], ⟨81864, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨4, 0⟩, ⟨39, 0⟩], ⟨81864, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 42540⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 4⟩, ⟨0, 39⟩], ⟨0, 77400⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 41⟩, ⟨0, 0⟩], ⟨0, 50220⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨54180, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 41⟩, ⟨0, 0⟩], ⟨0, 50220⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119921441638092564528180354352621123819308427886704365220334103956763443200⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0087_fast : w150D6Packet0087.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0087_checked : w150D6Packet0087.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0087_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0087_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0087) 32651735040000000000000 111410688000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0088Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11089, 12122, 12926, 13779, 14181, 15103], 22⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 1, 6, 7, 8], ![0, 13, 14, 6, 7, 8], ![0, 13, 14, 15, 7, 8], ![0, 13, 14, 15, 8, 16], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 6, 3, 4], ![0, 13, 1, 6, 7, 4], ![0, 13, 9, 2, 3, 4], ![0, 13, 9, 10, 3, 4], ![0, 13, 9, 10, 11, 4], ![0, 13, 14, 6, 3, 4], ![0, 13, 14, 6, 7, 4], ![0, 13, 14, 10, 3, 4], ![0, 13, 14, 10, 11, 4], ![0, 13, 14, 15, 7, 4], ![0, 13, 14, 15, 11, 4], ![0, 17, 13, 9, 10, 11], ![0, 17, 13, 14, 10, 11], ![0, 17, 13, 14, 15, 11], ![0, 17, 18, 19, 15, 11], ![0, 17, 18, 13, 9, 11], ![0, 17, 18, 13, 15, 11]], [
      ⟨⟨![⟨111, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨111, 0⟩, ⟨175, 0⟩], ⟨198084, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 51⟩, ⟨0, 35⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 131268⟩⟩, [0, 1, 2, 3], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 142836⟩⟩, [0, 1, 2, 3], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨111, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨143, 0⟩, ⟨143, 0⟩], ⟨198084, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨111, 0⟩, ⟨0, 21⟩, ⟨0, 53⟩, ⟨143, 0⟩, ⟨143, 0⟩], ⟨198084, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 15⟩, ⟨7, 0⟩], ⟨0, 6540⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 26136⟩⟩, [4, 5, 6, 7], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [4, 5, 6, 7], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 41⟩, ⟨17, 0⟩], ⟨0, 19620⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 41⟩, ⟨17, 0⟩], ⟨0, 19620⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨0, 15156⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26136⟩⟩, [8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨0, 15156⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 37⟩, ⟨0, 41⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨0, 15156⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨533, 0⟩, ⟨0, 68⟩, ⟨0, 96⟩, ⟨561, 0⟩, ⟨833, 0⟩], ⟨1071576, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 767⟩, ⟨0, 935⟩, ⟨0, 631⟩, ⟨0, 1071⟩, ⟨0, 935⟩], ⟨0, 2547540⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 455⟩, ⟨0, 663⟩, ⟨0, 455⟩, ⟨0, 663⟩, ⟨0, 527⟩], ⟨0, 1616724⟩⟩, [12, 13, 14], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45108⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨533, 0⟩, ⟨0, 68⟩, ⟨0, 96⟩, ⟨697, 0⟩, ⟨697, 0⟩], ⟨1071576, 0⟩⟩, [13, 18], [14, 19]⟩,
      ⟨⟨![⟨0, 533⟩, ⟨0, 731⟩, ⟨0, 499⟩, ⟨0, 765⟩, ⟨0, 629⟩], ⟨0, 1849428⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨0, 221⟩, ⟨0, 169⟩, ⟨0, 0⟩, ⟨136, 0⟩], ⟨0, 104148⟩⟩, [15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 533⟩, ⟨0, 731⟩, ⟨0, 499⟩, ⟨0, 697⟩, ⟨0, 697⟩], ⟨0, 1849428⟩⟩, [16, 20], [17, 21]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 34⟩, ⟨0, 22⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 116352⟩⟩, [18, 19, 22], [20, 21, 23]⟩,
      ⟨⟨![⟨0, 455⟩, ⟨0, 663⟩, ⟨0, 455⟩, ⟨0, 595⟩, ⟨0, 595⟩], ⟨0, 1616724⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨0, 221⟩, ⟨0, 169⟩, ⟨68, 0⟩, ⟨68, 0⟩], ⟨0, 104148⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨28368, 0⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 45108⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [25, 28], [26, 29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨31248, 0⟩⟩, [27], [28, 29]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 5, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [6, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [11, 11, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [12, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [16, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [17, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [18, 18, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21], [22, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21], [19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21], [23, 23, 24, 24, 24, 24, 24, 24, 21, 21, 21, 21, 21, 21], [25, 24, 24, 24, 24, 24, 24, 21, 21, 21, 21, 21, 21], [24, 24, 24, 24, 24, 24, 21, 21, 21, 21, 21, 21], [22, 26, 26, 27, 27, 21, 21, 21, 21, 21, 21], [26, 26, 27, 27, 21, 21, 21, 21, 21, 21], [25, 28, 28, 21, 21, 21, 21, 21, 21], [28, 28, 21, 21, 21, 21, 21, 21], [26, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21], [29, 29, 30, 30, 30], [31, 30, 30, 30], [30, 30, 30], [32, 32], [31], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722242144119921441638092564528180357275624398481114264294035345026672475135037931520⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_misc : w150D6Packet0088Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_vertices01 : sliceAll w150D6Packet0088Packet.geometry.vertices (fastVertexTest w150D6Packet0088Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_vertices02 : sliceAll w150D6Packet0088Packet.geometry.vertices (fastVertexTest w150D6Packet0088Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_vertices03 : sliceAll w150D6Packet0088Packet.geometry.vertices (fastVertexTest w150D6Packet0088Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_vertices04 : sliceAll w150D6Packet0088Packet.geometry.vertices (fastVertexTest w150D6Packet0088Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_vertices05 : sliceAll w150D6Packet0088Packet.geometry.vertices (fastVertexTest w150D6Packet0088Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_vertices_all : sliceLedger w150D6Packet0088Packet.geometry.vertices (fastVertexTest w150D6Packet0088Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0088_vertices01, w150D6Packet0088_vertices02, w150D6Packet0088_vertices03, w150D6Packet0088_vertices04, w150D6Packet0088_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_vertices_all_standard : sliceLedger w150D6Packet0088Packet.geometry.vertices (w150D6Packet0088Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0088_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_planes01 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_planes02 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_planes03 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_planes04 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_planes05 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_planes06 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_planes07 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_planes08 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_planes09 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_planes10 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_planes11 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_planes_all : sliceLedger w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0088_planes01, w150D6Packet0088_planes02, w150D6Packet0088_planes03, w150D6Packet0088_planes04, w150D6Packet0088_planes05, w150D6Packet0088_planes06, w150D6Packet0088_planes07, w150D6Packet0088_planes08, w150D6Packet0088_planes09, w150D6Packet0088_planes10, w150D6Packet0088_planes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_pairs01 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_pairs02 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_pairs03 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_pairs04 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_pairs05 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_pairs06 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_pairs07 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_pairs08 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_pairs_all : sliceLedger (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0088_pairs01, w150D6Packet0088_pairs02, w150D6Packet0088_pairs03, w150D6Packet0088_pairs04, w150D6Packet0088_pairs05, w150D6Packet0088_pairs06, w150D6Packet0088_pairs07, w150D6Packet0088_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_volumes01 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_volumes02 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_volumes03 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_volumes04 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_volumes05 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_volumes06 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_volumes07 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_volumes08 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_volumes09 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_volumes10 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_volumes_all : sliceLedger (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0088_volumes01, w150D6Packet0088_volumes02, w150D6Packet0088_volumes03, w150D6Packet0088_volumes04, w150D6Packet0088_volumes05, w150D6Packet0088_volumes06, w150D6Packet0088_volumes07, w150D6Packet0088_volumes08, w150D6Packet0088_volumes09, w150D6Packet0088_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0088 : List (ChamberPacket 5) := [w150D6Packet0088Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_checked : w150D6Packet0088.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0088_misc w150D6Packet0088_vertices_all_standard w150D6Packet0088_planes_all w150D6Packet0088_pairs_all w150D6Packet0088_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0088_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0088) 32651735040000000000000 2556145783200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0089 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6236, 6490, 6934, 7587, 7809, 8144], 12⟩, [⟨![558, 558, 558, 625, 625, 676], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 7, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 5, 6], ![0, 9, 2, 7, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 5, 6], ![0, 9, 10, 11, 5, 6]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 37⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [0, 4, 7], [1, 5, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨45756, 0⟩⟩, [0, 1, 4, 5], [2, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨45756, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨68280, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨68280, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨68280, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 1, 4, 4, 4], [1, 4, 4, 4], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722242144119921441638092564528180357274910774634761284511962527070476402753934458880⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0089_fast : w150D6Packet0089.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0089_checked : w150D6Packet0089.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0089_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0089_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0089) 32651735040000000000000 58437504000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0090 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6117, 6360, 7164, 7386, 7722, 8451], 12⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 7, 9, 5], ![0, 10, 1, 2, 6, 7], ![0, 10, 1, 8, 6, 7], ![0, 10, 1, 8, 7, 9], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 10200⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45108⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 45108⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 30600⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [1, 1, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0126 w150MassD6Chunk0126_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0126 w150MassD6Chunk0126_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0126 w150MassD6Chunk0126_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0126 w150MassD6Chunk0126_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0126 w150MassD6Chunk0126_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722242144119921441638092564528180357275668999971511323005017216006758968864643481600⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0090_fast : w150D6Packet0090.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0090_checked : w150D6Packet0090.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0090_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0090_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0090) 32651735040000000000000 1518922238400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0091 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7561, 7796, 7952, 8162, 8624, 10305], 14⟩, [⟨![550, 566, 566, 566, 566, 786], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 4, 5, 7], ![0, 1, 6, 4, 8, 7], ![0, 1, 6, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 10, 6, 4, 5, 7], ![0, 10, 6, 4, 8, 7], ![0, 10, 6, 3, 4, 5], ![0, 10, 9, 4, 5, 7], ![0, 10, 9, 4, 8, 7], ![0, 10, 9, 11, 8, 7], ![0, 10, 9, 11, 12, 7], ![0, 10, 9, 13, 11, 12], ![0, 10, 9, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 50940⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 71316⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨14508, 0⟩⟩, [1, 2, 5, 6], [3, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 57732⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 68⟩, ⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 76⟩, ⟨0, 8⟩], ⟨0, 147204⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 43⟩, ⟨0, 60⟩, ⟨8, 0⟩], ⟨0, 44148⟩⟩, [5, 6, 7], [13]⟩,
      ⟨⟨![⟨0, 1156⟩, ⟨0, 987⟩, ⟨0, 883⟩, ⟨0, 1260⟩, ⟨0, 168⟩], ⟨0, 2502468⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1156⟩, ⟨0, 867⟩, ⟨0, 1003⟩, ⟨0, 1260⟩, ⟨0, 168⟩], ⟨0, 2502468⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 916⟩, ⟨0, 695⟩, ⟨0, 799⟩, ⟨0, 1020⟩, ⟨0, 136⟩], ⟨0, 2003700⟩⟩, [8, 9], [12]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨60, 0⟩, ⟨8, 0⟩], ⟨124692, 0⟩⟩, [8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 578⟩, ⟨0, 357⟩, ⟨0, 578⟩, ⟨0, 630⟩, ⟨0, 84⟩], ⟨0, 1251234⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 4⟩], ⟨0, 47838⟩⟩, [10, 11], [12]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 4, 6, 6, 6, 6, 6, 7], [4, 6, 6, 6, 6, 6, 7], [6, 6, 6, 6, 6, 7], [8, 9, 9, 10, 11], [9, 9, 10, 11], [12, 13, 11], [13, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921441638092564528180357275669174196082537488403192401104407617926594560⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0091_fast : w150D6Packet0091.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0091_checked : w150D6Packet0091.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0091_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0091_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0091) 32651735040000000000000 790963250400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0092 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7996, 9016, 9892, 9924, 9940, 10832], 16⟩, [⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 8, 6, 7], ![0, 9, 1, 8, 6, 7]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨42540, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨79632, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨86, 0⟩, ⟨4, 0⟩, ⟨39, 0⟩], ⟨127620, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨86, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨127620, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 3, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119917990764919156692083166201328457635003355916885447822354640965837258752⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0092_fast : w150D6Packet0092.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0092_checked : w150D6Packet0092.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0092_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0092_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0092) 32651735040000000000000 518553600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0093 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8184, 9000, 9712, 9752, 10112, 10840], 16⟩, [⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 8, 4, 5], ![0, 9, 1, 2, 8, 4], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 2, 7, 3], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 2, 7, 3]], [
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨86, 0⟩, ⟨4, 0⟩, ⟨39, 0⟩], ⟨127620, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨50220, 0⟩⟩, [0, 1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 42540⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 4⟩, ⟨0, 39⟩], ⟨0, 77400⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨50220, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨54180, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨41, 0⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 6192⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 3960⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5], [1, 5, 5, 5], [5, 5, 5], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722242144119917990764919169246286636974689985306582202332218280027056522694651543552⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0093_fast : w150D6Packet0093.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0093_checked : w150D6Packet0093.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0093_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0093_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0093) 32651735040000000000000 10844160000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0094Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11442, 12134, 13174, 13521, 14009, 14920], 22⟩, [⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 6], ![0, 1, 3, 6, 8, 5], ![0, 1, 3, 7, 6, 8], ![0, 1, 3, 7, 9, 8], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 3, 7, 6], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 12, 4, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 11, 3, 6, 5], ![0, 10, 11, 3, 7, 6], ![0, 10, 11, 14, 6, 5], ![0, 10, 11, 14, 13, 5], ![0, 10, 11, 15, 7, 6], ![0, 10, 11, 15, 14, 6], ![0, 11, 3, 6, 8, 5], ![0, 11, 3, 7, 6, 8], ![0, 11, 3, 7, 9, 8], ![0, 11, 15, 7, 6, 8], ![0, 11, 15, 7, 9, 8], ![0, 11, 15, 16, 9, 8], ![0, 11, 15, 16, 17, 8], ![0, 11, 15, 14, 6, 8], ![0, 11, 15, 14, 17, 8], ![0, 11, 14, 6, 8, 5], ![0, 11, 14, 17, 8, 5], ![0, 11, 14, 17, 13, 5]], [
      ⟨⟨![⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨124020, 0⟩⟩, [0, 6], [1, 2, 7, 8]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨47, 0⟩], ⟨127980, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨4, 0⟩, ⟨0, 17⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨50220, 0⟩⟩, [1, 3, 7], [2, 4, 5, 8]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨54180, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 9540⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨169812, 0⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨114036, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 39⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 38556⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨108756, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [10, 23], [11, 24]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨0, 47⟩, ⟨117, 0⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨31068, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨151956, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨2489, 0⟩, ⟨2177, 0⟩, ⟨2145, 0⟩, ⟨2301, 0⟩, ⟨2301, 0⟩], ⟨6658380, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 4⟩, ⟨0, 78⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨0, 17712⟩⟩, [14, 28], [15, 29]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨45756, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨106200, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 2⟩, ⟨39, 0⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨36276, 0⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨121, 0⟩, ⟨82, 0⟩, ⟨78, 0⟩, ⟨117, 0⟩, ⟨78, 0⟩], ⟨276372, 0⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [18, 19, 20], [27, 28, 29]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 2⟩, ⟨39, 0⟩, ⟨0, 6⟩, ⟨2, 0⟩], ⟨40236, 0⟩⟩, [19, 21], [20, 22]⟩,
      ⟨⟨![⟨121, 0⟩, ⟨82, 0⟩, ⟨78, 0⟩, ⟨117, 0⟩, ⟨133, 0⟩], ⟨312672, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨14, 0⟩, ⟨0, 39⟩, ⟨24, 0⟩, ⟨16, 0⟩], ⟨0, 7836⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 51036⟩⟩, [23, 24], [25, 26]⟩,
      ⟨⟨![⟨119, 0⟩, ⟨78, 0⟩, ⟨78, 0⟩, ⟨111, 0⟩, ⟨127, 0⟩], ⟨301872, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨74, 0⟩, ⟨0, 0⟩, ⟨111, 0⟩, ⟨127, 0⟩], ⟨210360, 0⟩⟩, [27], [28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [4, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [12, 13, 13, 14, 14, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [13, 13, 14, 14, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [17, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20], [21, 19, 19, 19, 19, 19, 19, 20, 20, 20], [19, 19, 19, 19, 19, 19, 20, 20, 20], [21, 22, 22, 23, 23, 24, 24, 24], [22, 22, 23, 23, 24, 24, 24], [11, 25, 25, 24, 24, 24], [25, 25, 24, 24, 24], [26, 24, 24, 24], [24, 24, 24], [27, 27], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0130 w150MassD6Chunk0130_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0130 w150MassD6Chunk0130_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0130 w150MassD6Chunk0130_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0130 w150MassD6Chunk0130_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0130 w150MassD6Chunk0130_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722242144119917990764919169246286639897693259968388038739549259833394893872926031872⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_misc : w150D6Packet0094Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_vertices01 : sliceAll w150D6Packet0094Packet.geometry.vertices (fastVertexTest w150D6Packet0094Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_vertices02 : sliceAll w150D6Packet0094Packet.geometry.vertices (fastVertexTest w150D6Packet0094Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_vertices03 : sliceAll w150D6Packet0094Packet.geometry.vertices (fastVertexTest w150D6Packet0094Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_vertices04 : sliceAll w150D6Packet0094Packet.geometry.vertices (fastVertexTest w150D6Packet0094Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_vertices05 : sliceAll w150D6Packet0094Packet.geometry.vertices (fastVertexTest w150D6Packet0094Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_vertices_all : sliceLedger w150D6Packet0094Packet.geometry.vertices (fastVertexTest w150D6Packet0094Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0094_vertices01, w150D6Packet0094_vertices02, w150D6Packet0094_vertices03, w150D6Packet0094_vertices04, w150D6Packet0094_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_vertices_all_standard : sliceLedger w150D6Packet0094Packet.geometry.vertices (w150D6Packet0094Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0094_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_planes01 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_planes02 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_planes03 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_planes04 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_planes05 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_planes06 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_planes07 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_planes08 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_planes09 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_planes10 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 27 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_planes_all : sliceLedger w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0094_planes01, w150D6Packet0094_planes02, w150D6Packet0094_planes03, w150D6Packet0094_planes04, w150D6Packet0094_planes05, w150D6Packet0094_planes06, w150D6Packet0094_planes07, w150D6Packet0094_planes08, w150D6Packet0094_planes09, w150D6Packet0094_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_pairs01 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_pairs02 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_pairs03 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_pairs04 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_pairs05 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_pairs06 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_pairs07 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_pairs08 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_pairs_all : sliceLedger (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0094_pairs01, w150D6Packet0094_pairs02, w150D6Packet0094_pairs03, w150D6Packet0094_pairs04, w150D6Packet0094_pairs05, w150D6Packet0094_pairs06, w150D6Packet0094_pairs07, w150D6Packet0094_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_volumes01 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_volumes02 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_volumes03 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_volumes04 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_volumes05 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_volumes06 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_volumes07 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_volumes08 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_volumes09 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_volumes10 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_volumes_all : sliceLedger (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0094_volumes01, w150D6Packet0094_volumes02, w150D6Packet0094_volumes03, w150D6Packet0094_volumes04, w150D6Packet0094_volumes05, w150D6Packet0094_volumes06, w150D6Packet0094_volumes07, w150D6Packet0094_volumes08, w150D6Packet0094_volumes09, w150D6Packet0094_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0094 : List (ChamberPacket 5) := [w150D6Packet0094Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_checked : w150D6Packet0094.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0094_misc w150D6Packet0094_vertices_all_standard w150D6Packet0094_planes_all w150D6Packet0094_pairs_all w150D6Packet0094_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0094_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0094) 32651735040000000000000 114669619200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0095 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6384, 6408, 7032, 7470, 7770, 8136], 12⟩, [⟨![558, 558, 558, 625, 625, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 4], ![0, 1, 2, 6, 3, 4], ![0, 1, 8, 2, 9, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 6, 3], ![0, 10, 11, 2, 9, 5], ![0, 10, 1, 2, 9, 5], ![0, 10, 1, 2, 4, 5], ![0, 10, 1, 2, 7, 4]], [
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨45756, 0⟩⟩, [0, 4, 8], [1, 2, 5, 9]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 43⟩], ⟨0, 114036⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨68280, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 76⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 43⟩], ⟨0, 114036⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨45756, 0⟩⟩, [3, 7], [4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 68280⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [4, 4, 2, 2, 2, 2], [0, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [4, 4], [0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722242144119917990764919169246286639896979636122035058957476441877198821491822559232⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0095_fast : w150D6Packet0095.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0095_checked : w150D6Packet0095.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0095_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0095_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0095) 32651735040000000000000 6482534400 = true := by decide +kernel

end Goldbach.DS7.Finite

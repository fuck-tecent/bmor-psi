import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data025

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data055 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0129 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4792, 5058, 5232, 5580, 6484, 8854], 10⟩, [⟨![456, 528, 528, 528, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 1, 2, 3], ![0, 6, 7, 8, 1, 2], ![0, 6, 7, 8, 9, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨9432, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 17604⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722005001921163640545488351366279587923937004147561929287137117826621410194906677248⟩,
  ⟨⟨⟨![2962, 3018, 3102, 3270, 3904, 5344], 6⟩, [⟨![510, 510, 510, 510, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163640545488376474686529470660059490719622117802782236038684451417358336⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0129_fast : w150D6Packet0129.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0129_checked : w150D6Packet0129.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0129_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0129_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0129) 32651735040000000000000 1525536115200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0130 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7262, 7400, 7892, 8576, 9645, 13225], 15⟩, [⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 7], ![0, 1, 2, 6, 3, 4], ![0, 1, 3, 4, 5, 8], ![0, 9, 1, 2, 6, 7], ![0, 9, 10, 2, 6, 7], ![0, 9, 10, 11, 2, 6], ![0, 9, 10, 11, 12, 2], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 7], ![0, 10, 2, 6, 3, 4], ![0, 10, 13, 2, 3, 5], ![0, 10, 13, 2, 6, 3], ![0, 10, 13, 14, 2, 5], ![0, 10, 11, 14, 12, 2], ![0, 10, 11, 13, 2, 6], ![0, 10, 11, 13, 14, 2]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨31, 0⟩, ⟨31, 0⟩, ⟨0, 0⟩], ⟨50304, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 50304⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨25152, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨42552, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨18312, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [5, 9], [6, 7, 10]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [6, 15], [7, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [8, 11], [9, 10, 12]⟩,
      ⟨⟨![⟨256, 0⟩, ⟨16, 0⟩, ⟨240, 0⟩, ⟨256, 0⟩, ⟨45, 0⟩], ⟨432132, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨208, 0⟩, ⟨13, 0⟩, ⟨240, 0⟩, ⟨253, 0⟩, ⟨0, 0⟩], ⟨377196, 0⟩⟩, [8, 9, 10], [14, 15, 16]⟩,
      ⟨⟨![⟨120, 0⟩, ⟨0, 120⟩, ⟨104, 0⟩, ⟨120, 0⟩, ⟨0, 91⟩], ⟨64932, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨0, 13⟩], ⟨9276, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨30, 0⟩], ⟨36624, 0⟩⟩, [14], [15, 16]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 11, 11, 11], [7, 10, 10, 10, 11, 11, 11], [10, 10, 10, 11, 11, 11], [9, 12, 13, 13, 13], [12, 13, 13, 13], [13, 13, 13], [14, 14], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0179 w150MassD6Chunk0179_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0180 w150MassD6Chunk0180_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0180 w150MassD6Chunk0180_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0180 w150MassD6Chunk0180_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0180 w150MassD6Chunk0180_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0180 w150MassD6Chunk0180_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0180 w150MassD6Chunk0180_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0181 w150MassD6Chunk0181_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722005001921163640545487949631768523176368118657038843996486487275873245971674562560⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0130_fast : w150D6Packet0130.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0130_checked : w150D6Packet0130.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0130_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0130_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0130) 32651735040000000000000 1889385847200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0131Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9976, 10132, 10279, 11715, 12799, 17099], 20⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 3, 7, 6], ![0, 1, 2, 7, 8, 6], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 4, 9, 10], ![0, 1, 3, 6, 4, 10], ![0, 1, 3, 7, 11, 9], ![0, 1, 3, 7, 9, 10], ![0, 1, 3, 7, 6, 10], ![0, 12, 1, 2, 6, 4], ![0, 12, 1, 2, 8, 6], ![0, 12, 1, 6, 4, 10], ![0, 12, 13, 2, 6, 4], ![0, 12, 13, 2, 8, 6], ![0, 12, 13, 14, 2, 4], ![0, 15, 1, 7, 8, 6], ![0, 15, 1, 7, 11, 9], ![0, 15, 1, 7, 9, 10], ![0, 15, 1, 7, 6, 10], ![0, 15, 13, 7, 8, 6], ![0, 15, 12, 1, 8, 6], ![0, 15, 12, 1, 6, 10], ![0, 15, 12, 13, 8, 6], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 4], ![0, 16, 2, 3, 7, 6], ![0, 16, 2, 7, 8, 6], ![0, 16, 17, 2, 4, 5], ![0, 16, 17, 14, 2, 4], ![0, 16, 17, 18, 2, 5], ![0, 16, 17, 18, 19, 5], ![0, 16, 13, 7, 8, 6], ![0, 16, 13, 2, 6, 4], ![0, 16, 13, 2, 8, 6], ![0, 16, 13, 14, 2, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 4, 5, 24], [1, 6, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [0, 24], [2, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 16⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨0, 341⟩, ⟨0, 21⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 40872⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19], [10, 11, 12, 13, 14, 15, 21, 22, 23]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 21⟩, ⟨17, 0⟩, ⟨0, 21⟩], ⟨3036, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨21, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 1980⟩⟩, [1, 25], [2, 26]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨289, 0⟩, ⟨0, 651⟩, ⟨0, 5⟩, ⟨0, 630⟩], ⟨0, 456672⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨289, 0⟩, ⟨0, 651⟩, ⟨0, 5⟩, ⟨0, 357⟩], ⟨0, 276492⟩⟩, [4, 5], [7, 8, 9]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨0, 5⟩, ⟨0, 357⟩, ⟨0, 5⟩, ⟨0, 63⟩], ⟨0, 82452⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨0, 289⟩, ⟨651, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨5, 0⟩, ⟨357, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨68, 0⟩, ⟨294, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3348⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨0, 630⟩, ⟨0, 21⟩, ⟨0, 294⟩, ⟨289, 0⟩], ⟨0, 172656⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨315, 0⟩, ⟨21, 0⟩, ⟨294, 0⟩, ⟨0, 289⟩], ⟨172656, 0⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨17, 0⟩], ⟨0, 14292⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨38592, 0⟩⟩, [10, 11, 12, 13, 14, 15], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 42⟩, ⟨0, 357⟩, ⟨0, 357⟩, ⟨289, 0⟩], ⟨0, 242964⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨315, 0⟩, ⟨84, 0⟩, ⟨357, 0⟩, ⟨0, 289⟩], ⟨242964, 0⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨16, 0⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 16⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨73236, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [17], [19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 3⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩, ⟨0, 14⟩], ⟨9732, 0⟩⟩, [20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨16, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨3348, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3348⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨364, 0⟩, ⟨1234, 0⟩, ⟨0, 170⟩, ⟨476, 0⟩, ⟨0, 493⟩], ⟨699924, 0⟩⟩, [24, 25, 26], [27]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨36618, 0⟩⟩, [24, 25, 26, 27], [28, 29, 30, 31]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 10⟩, ⟨28, 0⟩, ⟨0, 29⟩], ⟨41172, 0⟩⟩, [24, 25, 26, 27], [32]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨55, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨0, 29⟩], ⟨54096, 0⟩⟩, [24, 25, 26, 27], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨0, 42⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47838⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [28], [30, 31]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 100⟩, ⟨0, 62⟩, ⟨0, 5⟩], ⟨0, 136848⟩⟩, [28, 29, 30, 31], [32]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 21⟩, ⟨0, 55⟩, ⟨0, 34⟩, ⟨0, 5⟩], ⟨0, 76536⟩⟩, [28, 29, 30, 31], [33, 34, 35]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨21, 0⟩, ⟨55, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [29], [30, 31]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨9, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨34, 0⟩, ⟨0, 23⟩], ⟨58056, 0⟩⟩, [32], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 23⟩, ⟨0, 53⟩, ⟨0, 34⟩, ⟨23, 0⟩], ⟨0, 58056⟩⟩, [33], [34]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨49, 0⟩, ⟨27, 0⟩, ⟨34, 0⟩, ⟨0, 23⟩], ⟨58056, 0⟩⟩, [33, 34], [35]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 0, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 12, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [14, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 20, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [21, 21, 21, 22, 4, 4, 4, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [24, 25, 22, 4, 4, 4, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [26, 22, 4, 4, 4, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [22, 4, 4, 4, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [27, 27, 27, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [28, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [0, 1, 30, 31, 31, 31, 31, 32, 33, 33, 33], [7, 30, 31, 31, 31, 31, 32, 33, 33, 33], [30, 31, 31, 31, 31, 32, 33, 33, 33], [31, 31, 31, 31, 32, 33, 33, 33], [34, 35, 35, 36, 37, 37, 37], [38, 38, 36, 37, 37, 37], [39, 36, 37, 37, 37], [36, 37, 37, 37], [40, 40, 40], [41, 42], [42], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0182 w150MassD6Chunk0182_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0182 w150MassD6Chunk0182_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0182 w150MassD6Chunk0182_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0182 w150MassD6Chunk0182_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0182 w150MassD6Chunk0182_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722005001921163640545385105596935947798733433083129009589925066284271148329726902272⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_misc : w150D6Packet0131Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_vertices01 : sliceAll w150D6Packet0131Packet.geometry.vertices (fastVertexTest w150D6Packet0131Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_vertices02 : sliceAll w150D6Packet0131Packet.geometry.vertices (fastVertexTest w150D6Packet0131Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_vertices03 : sliceAll w150D6Packet0131Packet.geometry.vertices (fastVertexTest w150D6Packet0131Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_vertices04 : sliceAll w150D6Packet0131Packet.geometry.vertices (fastVertexTest w150D6Packet0131Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_vertices05 : sliceAll w150D6Packet0131Packet.geometry.vertices (fastVertexTest w150D6Packet0131Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_vertices_all : sliceLedger w150D6Packet0131Packet.geometry.vertices (fastVertexTest w150D6Packet0131Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0131_vertices01, w150D6Packet0131_vertices02, w150D6Packet0131_vertices03, w150D6Packet0131_vertices04, w150D6Packet0131_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_vertices_all_standard : sliceLedger w150D6Packet0131Packet.geometry.vertices (w150D6Packet0131Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0131_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes01 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes02 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes03 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes04 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes05 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes06 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes07 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes08 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes09 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes10 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes11 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes12 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes13 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes14 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes15 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 42 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_planes_all : sliceLedger w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0131_planes01, w150D6Packet0131_planes02, w150D6Packet0131_planes03, w150D6Packet0131_planes04, w150D6Packet0131_planes05, w150D6Packet0131_planes06, w150D6Packet0131_planes07, w150D6Packet0131_planes08, w150D6Packet0131_planes09, w150D6Packet0131_planes10, w150D6Packet0131_planes11, w150D6Packet0131_planes12, w150D6Packet0131_planes13, w150D6Packet0131_planes14, w150D6Packet0131_planes15] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_pairs01 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_pairs02 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_pairs03 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_pairs04 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_pairs05 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_pairs06 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_pairs07 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_pairs08 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_pairs09 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_pairs_all : sliceLedger (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0131_pairs01, w150D6Packet0131_pairs02, w150D6Packet0131_pairs03, w150D6Packet0131_pairs04, w150D6Packet0131_pairs05, w150D6Packet0131_pairs06, w150D6Packet0131_pairs07, w150D6Packet0131_pairs08, w150D6Packet0131_pairs09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes01 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes02 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes03 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes04 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes05 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes06 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes07 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes08 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes09 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes10 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes11 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes12 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volumes_all : sliceLedger (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0131_volumes01, w150D6Packet0131_volumes02, w150D6Packet0131_volumes03, w150D6Packet0131_volumes04, w150D6Packet0131_volumes05, w150D6Packet0131_volumes06, w150D6Packet0131_volumes07, w150D6Packet0131_volumes08, w150D6Packet0131_volumes09, w150D6Packet0131_volumes10, w150D6Packet0131_volumes11, w150D6Packet0131_volumes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0131 : List (ChamberPacket 5) := [w150D6Packet0131Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_checked : w150D6Packet0131.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0131_misc w150D6Packet0131_vertices_all_standard w150D6Packet0131_planes_all w150D6Packet0131_pairs_all w150D6Packet0131_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0131_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0131) 32651735040000000000000 2021238198000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0132Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10393, 10615, 10783, 11085, 12571, 16553], 20⟩, [⟨![1077, 1077, 1077, 1077, 1320, 1572], 2⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 9], ![0, 1, 10, 2, 4, 5], ![0, 1, 10, 4, 11, 12], ![0, 1, 10, 4, 5, 12], ![0, 1, 10, 6, 7, 9], ![0, 1, 10, 7, 11, 12], ![0, 1, 10, 7, 9, 13], ![0, 1, 10, 7, 12, 13], ![0, 14, 2, 3, 4, 5], ![0, 14, 1, 3, 4, 5], ![0, 14, 1, 4, 11, 12], ![0, 14, 1, 4, 5, 12], ![0, 14, 15, 1, 11, 12], ![0, 16, 1, 7, 11, 12], ![0, 16, 1, 7, 9, 13], ![0, 16, 1, 7, 12, 13], ![0, 16, 1, 7, 8, 9], ![0, 16, 15, 1, 11, 12], ![0, 16, 17, 1, 9, 13], ![0, 16, 17, 1, 8, 9], ![0, 16, 17, 18, 9, 13]], [
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨29, 0⟩, ⟨29, 0⟩], ⟨55758, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 364⟩, ⟨0, 1234⟩, ⟨0, 799⟩, ⟨493, 0⟩, ⟨493, 0⟩], ⟨0, 699924⟩⟩, [0], [2, 3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 29⟩, ⟨0, 29⟩], ⟨41172, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 29⟩], ⟨54096, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨73236, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [14, 15, 16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47838⟩⟩, [1], [2, 3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [2], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 1⟩, ⟨31, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [2], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨14, 0⟩, ⟨0, 17⟩, ⟨0, 3⟩], ⟨0, 1980⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩, ⟨34, 0⟩, ⟨63, 0⟩], ⟨41580, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [3, 4], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 22440⟩⟩, [5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨34, 0⟩], ⟨22440, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 34⟩, ⟨29, 0⟩, ⟨5, 0⟩, ⟨34, 0⟩], ⟨22440, 0⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 22440⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 21⟩], ⟨63684, 0⟩⟩, [9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨13, 0⟩], ⟨77508, 0⟩⟩, [9], [14, 15, 16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨468, 0⟩, ⟨110, 0⟩, ⟨935, 0⟩, ⟨935, 0⟩, ⟨0, 357⟩], ⟨1082628, 0⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨156, 0⟩, ⟨275, 0⟩, ⟨330, 0⟩, ⟨55, 0⟩, ⟨0, 119⟩], ⟨360876, 0⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨26, 0⟩], ⟨90396, 0⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 468⟩, ⟨0, 825⟩, ⟨0, 220⟩, ⟨0, 935⟩, ⟨357, 0⟩], ⟨0, 1082628⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨21, 0⟩, ⟨55, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 4⟩, ⟨42, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [14, 15, 16], [17]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨8, 0⟩, ⟨0, 55⟩, ⟨0, 63⟩, ⟨0, 34⟩], ⟨0, 95676⟩⟩, [14, 15, 16, 17], [18]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [14, 15, 16, 17], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 25⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47838⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [18], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 21⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨18, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [19, 20], [21]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 5, 5, 5, 5, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 7, 8, 8, 8, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [9, 10, 11, 11, 11, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [10, 11, 11, 11, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [12, 12, 12, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [13, 14, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [15, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [18, 18, 19, 20, 20, 20, 20, 20, 20, 20, 20], [21, 19, 20, 20, 20, 20, 20, 20, 20, 20], [19, 20, 20, 20, 20, 20, 20, 20, 20], [20, 20, 20, 20, 20, 20, 20, 20], [22, 23, 24, 25, 26, 26, 26], [27, 24, 25, 26, 26, 26], [24, 25, 26, 26, 26], [25, 26, 26, 26], [28, 28, 28], [29, 30], [30], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163633805398438809275999131979661328221341180638960649128028053841117184⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_misc : w150D6Packet0132Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_vertices01 : sliceAll w150D6Packet0132Packet.geometry.vertices (fastVertexTest w150D6Packet0132Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_vertices02 : sliceAll w150D6Packet0132Packet.geometry.vertices (fastVertexTest w150D6Packet0132Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_vertices03 : sliceAll w150D6Packet0132Packet.geometry.vertices (fastVertexTest w150D6Packet0132Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_vertices04 : sliceAll w150D6Packet0132Packet.geometry.vertices (fastVertexTest w150D6Packet0132Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_vertices05 : sliceAll w150D6Packet0132Packet.geometry.vertices (fastVertexTest w150D6Packet0132Packet witness150Geometry) 16 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_vertices_all : sliceLedger w150D6Packet0132Packet.geometry.vertices (fastVertexTest w150D6Packet0132Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0132_vertices01, w150D6Packet0132_vertices02, w150D6Packet0132_vertices03, w150D6Packet0132_vertices04, w150D6Packet0132_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_vertices_all_standard : sliceLedger w150D6Packet0132Packet.geometry.vertices (w150D6Packet0132Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0132_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_planes01 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_planes02 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_planes03 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_planes04 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_planes05 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_planes06 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_planes07 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_planes08 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_planes09 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_planes10 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_planes11 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 30 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_planes_all : sliceLedger w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0132_planes01, w150D6Packet0132_planes02, w150D6Packet0132_planes03, w150D6Packet0132_planes04, w150D6Packet0132_planes05, w150D6Packet0132_planes06, w150D6Packet0132_planes07, w150D6Packet0132_planes08, w150D6Packet0132_planes09, w150D6Packet0132_planes10, w150D6Packet0132_planes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_pairs01 : sliceAll (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_pairs02 : sliceAll (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_pairs03 : sliceAll (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_pairs04 : sliceAll (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_pairs05 : sliceAll (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_pairs06 : sliceAll (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 20 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_pairs_all : sliceLedger (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0132_pairs01, w150D6Packet0132_pairs02, w150D6Packet0132_pairs03, w150D6Packet0132_pairs04, w150D6Packet0132_pairs05, w150D6Packet0132_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_volumes01 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_volumes02 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_volumes03 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_volumes04 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_volumes05 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_volumes06 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_volumes07 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_volumes08 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_volumes_all : sliceLedger (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0132_volumes01, w150D6Packet0132_volumes02, w150D6Packet0132_volumes03, w150D6Packet0132_volumes04, w150D6Packet0132_volumes05, w150D6Packet0132_volumes06, w150D6Packet0132_volumes07, w150D6Packet0132_volumes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0132 : List (ChamberPacket 5) := [w150D6Packet0132Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_checked : w150D6Packet0132.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0132_misc w150D6Packet0132_vertices_all_standard w150D6Packet0132_planes_all w150D6Packet0132_pairs_all w150D6Packet0132_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0132_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0132) 32651735040000000000000 1401774838200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0133 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4706, 4874, 5753, 6011, 6538, 8118], 10⟩, [⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨13, 0⟩, ⟨47, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩], ⟨46674, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094127414451254163608735728900212280333257577544875709038592⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0133_fast : w150D6Packet0133.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0133_checked : w150D6Packet0133.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0133_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0133_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0133) 32651735040000000000000 954612961200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0134 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7515, 7731, 8574, 9462, 10449, 13869], 16⟩, [⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 7, 9, 10, 11], ![0, 6, 7, 9, 11, 12], ![0, 6, 13, 7, 8, 9], ![0, 6, 13, 7, 9, 12], ![0, 6, 13, 14, 9, 12], ![0, 15, 8, 3, 4, 5], ![0, 15, 8, 9, 4, 5], ![0, 15, 8, 9, 10, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 7, 8, 9, 10], ![0, 15, 7, 9, 10, 11], ![0, 15, 7, 9, 11, 12]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 10], [1, 2, 3, 4, 5, 6, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 8⟩], ⟨0, 12828⟩⟩, [0], [7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 15⟩], ⟨0, 27240⟩⟩, [1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨10500, 0⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩], ⟨0, 54480⟩⟩, [2, 4, 12], [3, 5, 13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 30⟩], ⟨0, 54480⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨0, 30⟩, ⟨0, 255⟩, ⟨0, 255⟩, ⟨0, 272⟩], ⟨0, 436152⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩], ⟨25656, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21000⟩⟩, [7, 8, 9], [11, 12, 13]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨0, 30⟩, ⟨0, 255⟩, ⟨0, 255⟩, ⟨128, 0⟩], ⟨0, 172152⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21000⟩⟩, [11], [12, 13]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [5, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [5, 6, 4, 4, 4, 4, 4, 4, 4], [6, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4], [7, 7, 8, 9, 9, 9], [10, 8, 9, 9, 9], [8, 9, 9, 9], [0, 0, 0], [11, 11], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0189 w150MassD6Chunk0189_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094127414451254163782960300114695666309651922983628992151552⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0134_fast : w150D6Packet0134.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0134_checked : w150D6Packet0134.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0134_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0134_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0134) 32651735040000000000000 1419172293600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0135 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6791, 7013, 7919, 8438, 9067, 11172], 14⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 4, 5, 6], ![0, 1, 7, 2, 4, 5], ![0, 1, 7, 8, 9, 6], ![0, 1, 7, 8, 4, 6], ![0, 1, 7, 4, 5, 6], ![0, 10, 1, 8, 9, 6], ![0, 10, 1, 8, 4, 6], ![0, 10, 1, 3, 4, 6], ![0, 10, 11, 8, 9, 6], ![0, 10, 11, 8, 4, 6], ![0, 10, 11, 12, 9, 6], ![0, 10, 3, 4, 5, 6], ![0, 10, 11, 4, 5, 6], ![0, 10, 11, 13, 5, 6], ![0, 10, 11, 13, 12, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨13, 0⟩, ⟨5, 0⟩, ⟨21, 0⟩], ⟨19752, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨36768, 0⟩⟩, [0], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨28680, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨13, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨10824, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨208, 0⟩, ⟨208, 0⟩, ⟨19, 0⟩, ⟨0, 45⟩, ⟨0, 117⟩], ⟨116376, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨30, 0⟩], ⟨65448, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨9, 0⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨30, 0⟩], ⟨56520, 0⟩⟩, [2], [5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 37746⟩⟩, [3, 6, 9], [4, 7, 10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 37746⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨55404, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2232⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨55404, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨5, 0⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩], ⟨46674, 0⟩⟩, [14], [15]⟩]⟩,
    [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 5, 6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [7, 8, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [8, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [7, 8, 9, 9, 9, 10, 10, 10, 10], [8, 9, 9, 9, 10, 10, 10, 10], [9, 9, 9, 10, 10, 10, 10], [7, 11, 10, 10, 10, 10], [11, 10, 10, 10, 10], [10, 10, 10, 10], [12, 12, 12], [13, 13], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0190 w150MassD6Chunk0190_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722005001921163640545372250092581875876528923161819065805718912265975447233761378304⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0135_fast : w150D6Packet0135.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0135_checked : w150D6Packet0135.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0135_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0135_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0135) 32651735040000000000000 992709189000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0136Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11239, 11527, 12106, 13898, 14919, 19111], 23⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 1, 9, 3, 4, 10], ![0, 1, 9, 3, 10, 11], ![0, 1, 9, 2, 3, 4], ![0, 12, 8, 7, 6, 5], ![0, 12, 13, 8, 7, 6], ![0, 12, 14, 15, 16, 5], ![0, 12, 14, 15, 7, 5], ![0, 12, 14, 7, 6, 5], ![0, 12, 14, 13, 7, 6], ![0, 17, 1, 9, 10, 11], ![0, 17, 18, 1, 9, 11], ![0, 18, 1, 2, 3, 6], ![0, 18, 1, 2, 7, 6], ![0, 18, 1, 8, 7, 6], ![0, 18, 1, 9, 3, 11], ![0, 18, 1, 9, 2, 3], ![0, 18, 13, 8, 7, 6], ![0, 18, 19, 2, 3, 6], ![0, 18, 19, 2, 7, 6], ![0, 18, 19, 13, 7, 6], ![0, 20, 21, 22, 4, 5], ![0, 20, 21, 22, 16, 5], ![0, 20, 21, 2, 4, 5], ![0, 20, 21, 2, 7, 5], ![0, 20, 21, 15, 16, 5], ![0, 20, 21, 15, 7, 5], ![0, 20, 2, 3, 4, 5], ![0, 20, 2, 3, 6, 5], ![0, 20, 2, 7, 6, 5], ![0, 20, 14, 15, 16, 5], ![0, 20, 14, 15, 7, 5], ![0, 20, 14, 7, 6, 5], ![0, 20, 14, 13, 7, 6], ![0, 20, 19, 2, 3, 6], ![0, 20, 19, 2, 7, 6], ![0, 20, 19, 13, 7, 6]], [
      ⟨⟨![⟨130, 0⟩, ⟨1026, 0⟩, ⟨1785, 0⟩, ⟨2601, 0⟩, ⟨0, 896⟩], ⟨2487816, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨130, 0⟩, ⟨1026, 0⟩, ⟨1785, 0⟩, ⟨2601, 0⟩, ⟨1904, 0⟩], ⟨4335816, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨105, 0⟩, ⟨153, 0⟩, ⟨112, 0⟩], ⟨255048, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 357⟩, ⟨0, 341⟩, ⟨0, 0⟩], ⟨0, 415848⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨21, 0⟩, ⟨29, 0⟩, ⟨21, 0⟩], ⟨50376, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 21⟩, ⟨17, 0⟩, ⟨0, 21⟩], ⟨3036, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 13], [8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨21, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 42⟩, ⟨0, 50⟩, ⟨0, 21⟩], ⟨0, 73812⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨289, 0⟩, ⟨0, 357⟩, ⟨289, 0⟩, ⟨0, 630⟩], ⟨0, 128568⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨341, 0⟩, ⟨357, 0⟩, ⟨341, 0⟩, ⟨0, 0⟩], ⟨415848, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨30, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩], ⟨64272, 0⟩⟩, [7], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 45000⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 29⟩], ⟨0, 46728⟩⟩, [7, 8, 9, 10, 11, 12], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [7, 8, 9, 10, 11, 12], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨22, 0⟩], ⟨60168, 0⟩⟩, [8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 37746⟩⟩, [9, 28, 33], [10, 29, 34]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 37746⟩⟩, [9, 10, 33, 34], [11, 35]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 30⟩], ⟨0, 65448⟩⟩, [9, 10, 33, 34], [12, 36]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 9⟩, ⟨0, 30⟩, ⟨0, 5⟩, ⟨0, 30⟩], ⟨0, 56520⟩⟩, [11, 35], [12, 36]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 17⟩], ⟨14292, 0⟩⟩, [13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨73236, 0⟩⟩, [13, 14], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨875, 0⟩, ⟨357, 0⟩, ⟨1190, 0⟩, ⟨0, 289⟩], ⟨1172592, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨231, 0⟩, ⟨105, 0⟩, ⟨350, 0⟩, ⟨0, 85⟩], ⟨344880, 0⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 315⟩, ⟨0, 357⟩, ⟨0, 630⟩, ⟨289, 0⟩], ⟨0, 547632⟩⟩, [15, 16], [18, 19]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨63, 0⟩, ⟨21, 0⟩, ⟨84, 0⟩, ⟨0, 34⟩], ⟨75456, 0⟩⟩, [15, 16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨315, 0⟩, ⟨21, 0⟩, ⟨294, 0⟩, ⟨0, 289⟩], ⟨172656, 0⟩⟩, [15, 16, 17, 18, 19], [21, 22, 23]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨38592, 0⟩⟩, [15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 63⟩, ⟨0, 42⟩, ⟨0, 105⟩, ⟨34, 0⟩], ⟨0, 98892⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨630, 0⟩, ⟨357, 0⟩, ⟨630, 0⟩, ⟨0, 289⟩], ⟨547632, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨63, 0⟩, ⟨0, 231⟩, ⟨0, 294⟩, ⟨0, 391⟩], ⟨0, 538416⟩⟩, [20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [21, 37], [22, 38]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨21, 0⟩, ⟨15, 0⟩, ⟨40, 0⟩, ⟨0, 0⟩], ⟨44640, 0⟩⟩, [21, 22, 37, 38], [23, 39]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6744, 0⟩⟩, [24, 26, 27, 30, 31, 32], [25, 28, 29, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 18⟩, ⟨0, 21⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 63312⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 12⟩], ⟨0, 14796⟩⟩, [24, 25], [28, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 21⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 63312⟩⟩, [24, 25, 26, 27, 28, 29], [30, 31, 32]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 12⟩], ⟨0, 14796⟩⟩, [24, 25, 26, 27, 28, 29], [33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 57732⟩⟩, [24, 25, 26, 27, 28, 29], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨15, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨25668, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 104⟩, ⟨32, 0⟩, ⟨171, 0⟩, ⟨371, 0⟩, ⟨0, 136⟩], ⟨183108, 0⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨42, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨34, 0⟩], ⟨114648, 0⟩⟩, [30, 31], [32]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨8, 0⟩, ⟨0, 21⟩, ⟨29, 0⟩, ⟨0, 34⟩], ⟨0, 25368⟩⟩, [30, 31, 32], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 25⟩, ⟨0, 54⟩, ⟨0, 29⟩, ⟨0, 46⟩], ⟨0, 110472⟩⟩, [33, 34, 35, 36], [37, 38, 39]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 10, 4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [6, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 15, 15, 15, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [16, 17, 18, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [17, 18, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [19, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [6, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 23, 24, 24, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [23, 24, 24, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [28, 28, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [29, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [30, 30, 30, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [31, 32, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [32, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [33, 34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38], [34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38], [39, 33, 33, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38], [33, 33, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38], [16, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38], [36, 36, 36, 37, 37, 37, 37, 38, 38, 38], [40, 41, 33, 33, 33, 33, 42, 42, 42], [41, 33, 33, 33, 33, 42, 42, 42], [33, 33, 33, 33, 42, 42, 42], [16, 17, 18, 43, 43, 43], [17, 18, 43, 43, 43], [19, 43, 43, 43], [43, 43, 43], [31, 32], [32], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0194 w150MassD6Chunk0194_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0194 w150MassD6Chunk0194_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0194 w150MassD6Chunk0194_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0194 w150MassD6Chunk0194_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0194 w150MassD6Chunk0194_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722005001921163640545372250092581875876529097386390280289104888660320885987044491264⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_misc : w150D6Packet0136Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_vertices01 : sliceAll w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_vertices02 : sliceAll w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_vertices03 : sliceAll w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_vertices04 : sliceAll w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_vertices05 : sliceAll w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_vertices06 : sliceAll w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 20 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_vertices_all : sliceLedger w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0136_vertices01, w150D6Packet0136_vertices02, w150D6Packet0136_vertices03, w150D6Packet0136_vertices04, w150D6Packet0136_vertices05, w150D6Packet0136_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_vertices_all_standard : sliceLedger w150D6Packet0136Packet.geometry.vertices (w150D6Packet0136Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0136_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes01 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes02 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes03 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes04 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes05 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes06 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes07 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes08 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes09 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes10 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes11 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes12 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes13 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes14 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes15 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 42 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_planes_all : sliceLedger w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0136_planes01, w150D6Packet0136_planes02, w150D6Packet0136_planes03, w150D6Packet0136_planes04, w150D6Packet0136_planes05, w150D6Packet0136_planes06, w150D6Packet0136_planes07, w150D6Packet0136_planes08, w150D6Packet0136_planes09, w150D6Packet0136_planes10, w150D6Packet0136_planes11, w150D6Packet0136_planes12, w150D6Packet0136_planes13, w150D6Packet0136_planes14, w150D6Packet0136_planes15] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_pairs01 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_pairs02 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_pairs03 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_pairs04 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_pairs05 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_pairs06 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_pairs07 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_pairs08 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_pairs09 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_pairs10 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_pairs_all : sliceLedger (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0136_pairs01, w150D6Packet0136_pairs02, w150D6Packet0136_pairs03, w150D6Packet0136_pairs04, w150D6Packet0136_pairs05, w150D6Packet0136_pairs06, w150D6Packet0136_pairs07, w150D6Packet0136_pairs08, w150D6Packet0136_pairs09, w150D6Packet0136_pairs10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes01 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes02 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes03 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes04 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes05 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes06 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes07 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes08 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes09 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes10 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes11 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes12 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes13 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes14 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volumes_all : sliceLedger (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0136_volumes01, w150D6Packet0136_volumes02, w150D6Packet0136_volumes03, w150D6Packet0136_volumes04, w150D6Packet0136_volumes05, w150D6Packet0136_volumes06, w150D6Packet0136_volumes07, w150D6Packet0136_volumes08, w150D6Packet0136_volumes09, w150D6Packet0136_volumes10, w150D6Packet0136_volumes11, w150D6Packet0136_volumes12, w150D6Packet0136_volumes13, w150D6Packet0136_volumes14] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0136 : List (ChamberPacket 5) := [w150D6Packet0136Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_checked : w150D6Packet0136.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0136_misc w150D6Packet0136_vertices_all_standard w150D6Packet0136_planes_all w150D6Packet0136_pairs_all w150D6Packet0136_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0136_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0136) 32651735040000000000000 2438717236200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0137Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8348, 8702, 9821, 10031, 10870, 13428], 17⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 4], ![0, 1, 6, 8, 4, 5], ![0, 1, 6, 8, 9, 10], ![0, 1, 6, 8, 10, 5], ![0, 1, 6, 8, 7, 4], ![0, 1, 11, 12, 8, 9], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 8, 4, 5], ![0, 1, 11, 8, 9, 10], ![0, 1, 11, 8, 10, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 15, 12, 8, 9], ![0, 13, 11, 12, 8, 9], ![0, 13, 11, 3, 4, 5], ![0, 13, 11, 8, 4, 5], ![0, 13, 11, 8, 9, 10], ![0, 13, 11, 8, 10, 5]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 39⟩, ⟨0, 13⟩, ⟨0, 30⟩], ⟨0, 75492⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2232⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩], ⟨17460, 0⟩⟩, [0, 1, 2], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨23400, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 27900⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 17⟩], ⟨0, 37944⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨25, 0⟩, ⟨8, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨46872, 0⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨5, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [3, 4, 5, 6], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 8⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [4, 10, 17], [5, 11, 18]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 47⟩, ⟨0, 4⟩], ⟨0, 55404⟩⟩, [7, 14], [8, 15]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 38⟩, ⟨0, 13⟩], ⟨0, 65448⟩⟩, [7, 14], [9, 10, 11, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 30⟩, ⟨0, 47⟩, ⟨0, 13⟩, ⟨0, 38⟩], ⟨0, 93348⟩⟩, [8, 15], [9, 10, 11, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 529⟩, ⟨0, 240⟩, ⟨0, 376⟩, ⟨0, 104⟩, ⟨0, 529⟩], ⟨0, 997884⟩⟩, [9, 16], [10, 17]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 255⟩, ⟨0, 287⟩, ⟨0, 223⟩, ⟨0, 323⟩], ⟨0, 793458⟩⟩, [9, 16], [11, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 38⟩], ⟨0, 39900⟩⟩, [12], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 38⟩, ⟨0, 13⟩], ⟨0, 51300⟩⟩, [13], [14, 15, 16, 17, 18]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [5, 6, 7, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3], [9, 7, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3], [7, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3], [8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3], [10, 11, 11, 11, 3, 3, 3, 3, 3, 3, 3], [12, 12, 12, 3, 3, 3, 3, 3, 3, 3], [13, 14, 3, 3, 3, 3, 3, 3, 3], [9, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3], [15, 16, 16, 16, 16, 16], [17, 17, 17, 17, 17], [10, 11, 11, 11], [12, 12, 12], [13, 14], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨19, by decide⟩],
    161390602950985728260060282036213558722005001921163633805385583304921927209775151406911397396432806630832326957875593216⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_misc : w150D6Packet0137Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_vertices01 : sliceAll w150D6Packet0137Packet.geometry.vertices (fastVertexTest w150D6Packet0137Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_vertices02 : sliceAll w150D6Packet0137Packet.geometry.vertices (fastVertexTest w150D6Packet0137Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_vertices03 : sliceAll w150D6Packet0137Packet.geometry.vertices (fastVertexTest w150D6Packet0137Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_vertices04 : sliceAll w150D6Packet0137Packet.geometry.vertices (fastVertexTest w150D6Packet0137Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_vertices_all : sliceLedger w150D6Packet0137Packet.geometry.vertices (fastVertexTest w150D6Packet0137Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0137_vertices01, w150D6Packet0137_vertices02, w150D6Packet0137_vertices03, w150D6Packet0137_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_vertices_all_standard : sliceLedger w150D6Packet0137Packet.geometry.vertices (w150D6Packet0137Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0137_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_planes01 : sliceAll w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_planes02 : sliceAll w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_planes03 : sliceAll w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_planes04 : sliceAll w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_planes05 : sliceAll w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_planes06 : sliceAll w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_planes_all : sliceLedger w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0137_planes01, w150D6Packet0137_planes02, w150D6Packet0137_planes03, w150D6Packet0137_planes04, w150D6Packet0137_planes05, w150D6Packet0137_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_pairs01 : sliceAll (List.range w150D6Packet0137Packet.geometry.faces.length) w150D6Packet0137Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_pairs02 : sliceAll (List.range w150D6Packet0137Packet.geometry.faces.length) w150D6Packet0137Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_pairs03 : sliceAll (List.range w150D6Packet0137Packet.geometry.faces.length) w150D6Packet0137Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_pairs04 : sliceAll (List.range w150D6Packet0137Packet.geometry.faces.length) w150D6Packet0137Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_pairs05 : sliceAll (List.range w150D6Packet0137Packet.geometry.faces.length) w150D6Packet0137Packet.pairTests 16 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_pairs_all : sliceLedger (List.range w150D6Packet0137Packet.geometry.faces.length) w150D6Packet0137Packet.pairTests 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0137_pairs01, w150D6Packet0137_pairs02, w150D6Packet0137_pairs03, w150D6Packet0137_pairs04, w150D6Packet0137_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_volumes01 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_volumes02 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_volumes03 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_volumes04 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_volumes05 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_volumes06 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_volumes07 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_volumes_all : sliceLedger (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0137_volumes01, w150D6Packet0137_volumes02, w150D6Packet0137_volumes03, w150D6Packet0137_volumes04, w150D6Packet0137_volumes05, w150D6Packet0137_volumes06, w150D6Packet0137_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0137 : List (ChamberPacket 5) := [w150D6Packet0137Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_checked : w150D6Packet0137.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0137_misc w150D6Packet0137_vertices_all_standard w150D6Packet0137_planes_all w150D6Packet0137_pairs_all w150D6Packet0137_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0137_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0137) 32651735040000000000000 117188572500 = true := by decide +kernel

end Goldbach.DS7.Finite

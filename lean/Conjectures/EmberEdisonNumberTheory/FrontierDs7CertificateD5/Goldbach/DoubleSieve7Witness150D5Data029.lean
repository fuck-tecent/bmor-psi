import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data015
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data016

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data029 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0118 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3657, 3667, 5290, 5418, 10768], 8⟩, [⟨![456, 456, 662, 676, 1350], 1⟩, ⟨![456, 456, 668, 676, 1344], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![456, 456, 660, 678, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![457, 457, 660, 676, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 3780⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 5808⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 5808⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨4, by decide⟩],
    14134775254479530674266542114492846214992532228376012989096370526857723904⟩,
  ⟨⟨⟨![2281, 2283, 3302, 3382, 6752], 5⟩, [⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 456, 662, 676, 1350], 1⟩, ⟨![456, 456, 660, 678, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![457, 457, 660, 676, 1350], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨5, by decide⟩],
    14134775254479530674266542114492840770474661493360597575102651618566340608⟩,
  ⟨⟨⟨![7146, 7662, 7992, 9930, 10470], 12⟩, [⟨![660, 660, 660, 810, 810], 1⟩, ⟨![660, 660, 672, 804, 804], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![660, 660, 660, 786, 834], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 3], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 3], ![0, 10, 11, 5, 3], ![0, 10, 11, 9, 3]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨13, 0⟩, ⟨26, 0⟩], ⟨21720, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2130⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 15480⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨32, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩], ⟨46800, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨11, 0⟩], ⟨990, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨35, 0⟩, ⟨168, 0⟩, ⟨32, 0⟩], ⟨170460, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 21⟩, ⟨0, 4⟩], ⟨0, 19740⟩⟩, [6, 7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 15480⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 27⟩, ⟨0, 8⟩, ⟨22, 0⟩], ⟨1980, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9], [8, 8, 9, 9], [6, 10, 10], [10, 10], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨17, by decide⟩],
    14134775254479530674266518730467334929794957423028016349909383324167569408⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0118_fast : w150D5Packet0118.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0118_checked : w150D5Packet0118.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0118_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0118_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0118) 96745881600000000 1638781440 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0119 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6759, 7533, 7968, 10092, 10848], 12⟩, [⟨![594, 660, 660, 786, 900], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 8, 3, 5, 4], ![0, 8, 3, 6, 5], ![0, 8, 10, 6, 5], ![0, 8, 10, 11, 5], ![0, 8, 11, 5, 4], ![0, 8, 11, 9, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 13⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 28620⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 8⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨19800, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨2, 0⟩, ⟨0, 19⟩], ⟨0, 34932⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 22308⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [4, 6, 7, 8], [5, 9, 10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨21, 0⟩, ⟨30, 0⟩, ⟨19, 0⟩], ⟨58692, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 221⟩, ⟨0, 145⟩, ⟨26, 0⟩, ⟨0, 247⟩], ⟨0, 403956⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 68⟩, ⟨0, 221⟩, ⟨0, 60⟩], ⟨0, 237900⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 7, 7, 5, 5], [7, 7, 5, 5], [5, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨29, by decide⟩],
    14134775254479530674266518730466986480651230382041429854311373193519038464⟩,
  ⟨⟨⟨![4164, 4908, 5304, 7176, 7248], 8⟩, [⟨![468, 660, 660, 900, 912], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 4], ![0, 5, 3, 7, 6], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨28800, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨15, 0⟩], ⟨1620, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨2, by decide⟩],
    14134775254479530674266518730466986480651230391944950168594415392678477824⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0119_fast : w150D5Packet0119.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0119_checked : w150D5Packet0119.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0119_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0119_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0119) 96745881600000000 309671424 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0120 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6705, 7515, 8016, 10068, 10896], 12⟩, [⟨![615, 615, 672, 786, 912], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 6, 2, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 10, 1, 5, 4], ![0, 10, 1, 6, 5], ![0, 10, 9, 5, 4], ![0, 10, 9, 11, 4], ![0, 10, 8, 6, 5], ![0, 10, 8, 9, 5]], [
      ⟨⟨![⟨287, 0⟩, ⟨321, 0⟩, ⟨32, 0⟩, ⟨272, 0⟩], ⟨609216, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨287, 0⟩, ⟨321, 0⟩, ⟨287, 0⟩, ⟨272, 0⟩], ⟨780576, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨49, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨49440, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨27780, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 12996⟩⟩, [4, 6, 7, 10], [5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨10080, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨0, 32⟩], ⟨0, 16416⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 34⟩, ⟨0, 221⟩, ⟨0, 26⟩], ⟨0, 168948⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 2⟩], ⟨7164, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [3, 3, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 5, 5, 7, 7], [5, 5, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨14, by decide⟩],
    14134775254479530674266518730466986480651230382041505412175094709795946496⟩,
  ⟨⟨⟨![5160, 6120, 6672, 8952, 9096], 10⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 6, 5], ![0, 7, 1, 6, 5], ![0, 7, 8, 1, 5], ![0, 9, 1, 2, 4], ![0, 9, 1, 4, 5], ![0, 9, 8, 1, 5]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 22164⟩⟩, [0, 5], [1, 2, 6]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 30600⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 34248⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨34476, 0⟩⟩, [3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 16⟩, ⟨0, 1⟩], ⟨0, 30828⟩⟩, [5, 6], [7]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2], [3, 1, 1, 2, 2, 2], [1, 1, 2, 2, 2], [2, 4, 4, 4], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨22, by decide⟩],
    14134775254479530674266518730466986480651230391945025726458136908955385856⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0120_fast : w150D5Packet0120.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0120_checked : w150D5Packet0120.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0120_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0120_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0120) 96745881600000000 328582656 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0121 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5100, 5676, 6660, 8808, 9756], 10⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 660, 900, 924], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 2, 6], ![0, 7, 8, 2, 4], ![0, 7, 5, 2, 4], ![0, 7, 5, 2, 6], ![0, 9, 1, 5, 6], ![0, 9, 7, 5, 6]], [
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩], ⟨21564, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨4, 0⟩], ⟨18192, 0⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨16392, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨6048, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨7848, 0⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨6048, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0081 w150MassD5Chunk0081_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨0, by decide⟩],
    14134775254479530674266518730466812256081963019880999892473397091795730432⟩,
  ⟨⟨⟨![4788, 6090, 6648, 8616, 9858], 10⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 660, 660, 900, 924], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 6], ![0, 1, 5, 2, 4], ![0, 7, 1, 5, 6], ![0, 8, 5, 2, 6], ![0, 8, 5, 2, 4], ![0, 8, 9, 2, 6], ![0, 8, 9, 7, 6], ![0, 8, 7, 5, 6]], [
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 16968⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1356⟩⟩, [0, 1, 2, 4, 5], [3, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 28188⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨22140, 0⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 7848⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 33360⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨10308, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨13020, 0⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2], [4, 4, 4, 4, 4], [3, 5, 5, 1], [5, 5, 1], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨9, by decide⟩],
    14134775254479530674266518730466812256081963019881000187620176371241713664⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0121_fast : w150D5Packet0121.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0121_checked : w150D5Packet0121.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0121_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0121_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0121) 96745881600000000 2741382144 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0122 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6756, 7296, 7992, 9858, 11298], 12⟩, [⟨![621, 621, 660, 786, 912], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![615, 615, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 18⟩, ⟨0, 2⟩], ⟨0, 15936⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨13, 0⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 45552⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 9⟩, ⟨0, 1⟩], ⟨0, 7968⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 34⟩], ⟨0, 30528⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 16848⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 15264⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 45552⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 16848⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 912⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 1, 1, 7, 7], [1, 1, 7, 7], [6, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨21, by decide⟩],
    14134775254479530674266518730466812256079366861548212164376089644471681024⟩,
  ⟨⟨⟨![7404, 8352, 9312, 12150, 13182], 14⟩, [⟨![564, 564, 660, 900, 912], 1⟩, ⟨![570, 570, 660, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![558, 558, 660, 900, 924], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 10, 9], ![0, 7, 8, 10, 11], ![0, 7, 12, 10, 11], ![0, 13, 10, 3, 4], ![0, 13, 10, 9, 4], ![0, 13, 2, 3, 4], ![0, 13, 2, 5, 4], ![0, 13, 8, 9, 4], ![0, 13, 8, 5, 4], ![0, 13, 8, 10, 9], ![0, 13, 8, 10, 11]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩], ⟨7968, 0⟩⟩, [0, 11], [1, 12]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨15936, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1128⟩⟩, [0, 1, 2, 11, 12], [3, 4, 5, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 11, 12], [6, 7, 8, 15, 16]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 1⟩], ⟨0, 16428⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩], ⟨16992, 0⟩⟩, [3, 13], [4, 14]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨33984, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1788⟩⟩, [3, 4, 5, 13, 14], [6, 7, 8, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 1⟩], ⟨0, 7404⟩⟩, [3, 4, 5], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 25020⟩⟩, [6, 15], [7, 16]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 16⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 25020⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨8, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨6900, 0⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨0, 3240⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨32856, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨14808, 0⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 13800⟩⟩, [9, 10], [15, 16]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 11, 11, 11, 11, 11, 11, 11, 11], [10, 11, 11, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11, 11, 11], [12, 13, 13, 14, 14, 15, 15], [13, 13, 14, 14, 15, 15], [0, 2, 2, 3, 3], [2, 2, 3, 3], [5, 7, 7], [7, 7], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0082 w150MassD5Chunk0082_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨8, by decide⟩],
    14134775254479530674266518730466812256079366871451732478659131843631120384⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0122_fast : w150D5Packet0122.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0122_checked : w150D5Packet0122.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0122_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0122_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0122) 96745881600000000 2085709824 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0123 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6450, 7398, 7992, 9654, 11706], 12⟩, [⟨![582, 660, 660, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩], ⟨0, 3948⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 0⟩], ⟨0, 15024⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨13236, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨11076, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨2, 0⟩], ⟨0, 10968⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 30⟩], ⟨0, 37440⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 1, 1], [7, 7, 1, 1], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨20, by decide⟩],
    14134775254479530674266518730466812256079366861548212459522868923917664256⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0123_fast : w150D5Packet0123.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0123_checked : w150D5Packet0123.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0123_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0123_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0123) 96745881600000000 1218779136 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0124 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8022, 9990, 10644, 13326, 15618], 16⟩, [⟨![456, 660, 660, 900, 924], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 5, 4], ![0, 11, 1, 2, 5], ![0, 11, 1, 6, 5], ![0, 11, 7, 2, 5], ![0, 11, 7, 10, 5], ![0, 11, 12, 6, 5], ![0, 11, 12, 10, 5], ![0, 12, 13, 6, 4], ![0, 12, 13, 9, 4], ![0, 12, 10, 9, 4], ![0, 12, 10, 5, 4], ![0, 12, 6, 5, 4], ![0, 14, 1, 3, 4], ![0, 14, 1, 6, 4], ![0, 14, 8, 3, 4], ![0, 14, 8, 9, 4], ![0, 14, 13, 6, 4], ![0, 14, 13, 9, 4], ![0, 14, 13, 1, 6], ![0, 14, 13, 1, 15]], [
      ⟨⟨![⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 41772⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12], [2, 10, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩], ⟨16428, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 52332⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩, ⟨1, 0⟩], ⟨12780, 0⟩⟩, [0, 1, 2, 20, 21], [15, 16, 17, 18, 19, 24, 25]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34476, 0⟩⟩, [0, 1, 2], [20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [3, 22], [4, 23]⟩,
      ⟨⟨![⟨0, 285⟩, ⟨0, 293⟩, ⟨0, 319⟩, ⟨0, 60⟩], ⟨0, 587880⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 4⟩], ⟨0, 12264⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 4⟩], ⟨0, 37344⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2256, 0⟩⟩, [3, 4, 5, 6, 7, 8], [20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 36024⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨23, 0⟩, ⟨49, 0⟩, ⟨4, 0⟩], ⟨59784, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 76⟩, ⟨0, 77⟩, ⟨0, 76⟩, ⟨0, 16⟩], ⟨0, 150036⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨28368, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨10308, 0⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨15252, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨35592, 0⟩⟩, [9, 10, 11, 12, 13, 14], [20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨18060, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨5040, 0⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 14136⟩⟩, [15, 16], [19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1356, 0⟩⟩, [15, 16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 136⟩, ⟨0, 16⟩], ⟨0, 122676⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 33312⟩⟩, [17, 18], [19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨33, 0⟩, ⟨17, 0⟩], ⟨27180, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 1620⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨16620, 0⟩⟩, [20, 21], [26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨900, 0⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨1140, 0⟩⟩, [22, 23], [26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 1260⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨240, 0⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨5400, 0⟩⟩, [26], [27]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [11, 12, 12, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [12, 12, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [13, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [1, 14, 14, 15, 15, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [14, 14, 15, 15, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [18, 1, 1, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [1, 1, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [19, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [20, 21, 21, 22, 23, 23, 23, 23, 23, 23, 23, 23], [21, 21, 22, 23, 23, 23, 23, 23, 23, 23, 23], [24, 25, 23, 23, 23, 23, 23, 23, 23, 23], [25, 23, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23, 23], [26, 27, 27, 4, 4, 28, 28], [27, 27, 4, 4, 28, 28], [6, 29, 29, 30, 30], [29, 29, 30, 30], [31, 32, 32], [32, 32], [33], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨18, by decide⟩],
    14134775254479530674266518730466812256079366871451732773805911123077103616⟩,
  ⟨⟨⟨![4536, 4572, 5328, 6306, 8058], 8⟩, [⟨![582, 582, 660, 786, 990], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨22, by decide⟩],
    14134775254479530674266518730466812256079366861548212477951598599117733888⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0124_fast : w150D5Packet0124.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0124_checked : w150D5Packet0124.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0124_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0124_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0124) 96745881600000000 644848128 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0125 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4500, 4536, 5328, 6342, 8094], 8⟩, [⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨26, by decide⟩],
    14134775254479530674266518730466812256079366871451732792234640798277173248⟩,
  ⟨⟨⟨![3984, 4176, 5328, 7008, 8304], 8⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 6], ![0, 1, 5, 2, 3], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨4, 0⟩], ⟨18192, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 16392⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨30, by decide⟩],
    14134775254479530674266518730466725143796031259634353268573894559133597696⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0125_fast : w150D5Packet0125.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0125_checked : w150D5Packet0125.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0125_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0125_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0125) 96745881600000000 513464832 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0126 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7692, 9138, 10644, 13332, 16794], 16⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 3, 4, 6], ![0, 7, 8, 2, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 3, 5], ![0, 7, 9, 3, 5], ![0, 7, 9, 10, 5], ![0, 7, 11, 2, 5], ![0, 7, 11, 10, 5], ![0, 12, 7, 9, 10], ![0, 12, 7, 11, 10], ![0, 12, 13, 11, 10], ![0, 13, 11, 2, 5], ![0, 13, 11, 10, 5], ![0, 13, 1, 2, 5], ![0, 13, 14, 1, 5], ![0, 12, 9, 3, 5], ![0, 12, 9, 10, 5], ![0, 12, 15, 3, 5], ![0, 12, 15, 14, 5], ![0, 12, 13, 10, 5], ![0, 12, 13, 14, 5]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 22140⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨27312, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 38532⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 21⟩], ⟨0, 40104⟩⟩, [0, 1, 2], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1356⟩⟩, [0, 1, 2], [13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 28188⟩⟩, [0, 1, 2], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨38, 0⟩, ⟨361, 0⟩, ⟨4, 0⟩], ⟨410808, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨608, 0⟩, ⟨285, 0⟩, ⟨64, 0⟩], ⟨739548, 0⟩⟩, [3], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨38, 0⟩, ⟨361, 0⟩, ⟨4, 0⟩], ⟨263520, 0⟩⟩, [3], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨25170, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨15480, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [13, 14, 15, 16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨49392, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨38, 0⟩, ⟨361, 0⟩, ⟨4, 0⟩], ⟨267168, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨15774, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨38, 0⟩, ⟨361, 0⟩, ⟨4, 0⟩], ⟨248016, 0⟩⟩, [4, 5], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨36, 0⟩, ⟨2, 0⟩], ⟨36390, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 38⟩, ⟨217, 0⟩, ⟨0, 4⟩], ⟨102456, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨26082, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨8988, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨38, 0⟩, ⟨285, 0⟩, ⟨30, 0⟩], ⟨236760, 0⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨14340, 0⟩⟩, [10, 11, 12], [13, 14, 15, 16]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨32994, 0⟩⟩, [10, 11, 12], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 323⟩, ⟨0, 34⟩], ⟨0, 241956⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨38, 0⟩, ⟨361, 0⟩, ⟨68, 0⟩], ⟨334800, 0⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩, ⟨17, 0⟩], ⟨54270, 0⟩⟩, [13, 14], [16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 7848⟩⟩, [13, 14, 15, 16], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨46422, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨15, 0⟩, ⟨0, 15⟩], ⟨0, 23094⟩⟩, [17, 19, 20], [18, 21, 22]⟩,
      ⟨⟨![⟨263, 0⟩, ⟨323, 0⟩, ⟨255, 0⟩, ⟨255, 0⟩], ⟨701838, 0⟩⟩, [17, 18], [19, 20]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨38, 0⟩, ⟨225, 0⟩, ⟨30, 0⟩], ⟨200808, 0⟩⟩, [17, 18], [21, 22]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨10308, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨293, 0⟩, ⟨323, 0⟩, ⟨0, 0⟩, ⟨255, 0⟩], ⟨547218, 0⟩⟩, [21], [22]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 13, 13, 14, 14, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [13, 13, 14, 14, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [15, 16, 16, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [16, 16, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [17, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [18, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21], [19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21], [20, 20, 20, 20, 21, 21, 21, 21, 21, 21], [22, 23, 24, 25, 25, 25, 25, 25, 25], [23, 24, 25, 25, 25, 25, 25, 25], [26, 25, 25, 25, 25, 25, 25], [25, 25, 25, 25, 25, 25], [27, 28, 28, 29, 29], [28, 28, 29, 29], [30, 27, 27], [27, 27], [31], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨18, by decide⟩],
    14134775254479530674266518730466725143796031259634353563720673838579580928⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0126_fast : w150D5Packet0126.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0126_checked : w150D5Packet0126.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0126_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0126_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0126) 96745881600000000 2964833280 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0127 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7098, 7422, 9312, 11496, 15072], 14⟩, [⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![513, 513, 672, 786, 1116], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 6], ![0, 1, 2, 5, 4], ![0, 1, 5, 7, 8], ![0, 1, 5, 6, 8], ![0, 1, 2, 9, 8], ![0, 1, 2, 6, 8], ![0, 10, 1, 3, 4], ![0, 11, 1, 7, 8], ![0, 11, 1, 9, 8], ![0, 11, 12, 7, 8], ![0, 13, 5, 7, 8], ![0, 13, 5, 6, 8], ![0, 13, 12, 7, 8]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨323, 0⟩, ⟨0, 13⟩], ⟨222684, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨38, 0⟩, ⟨17, 0⟩], ⟨58164, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 5⟩, ⟨331, 0⟩, ⟨0, 26⟩], ⟨206328, 0⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 2⟩], ⟨10968, 0⟩⟩, [0, 1, 2, 7], [5, 6, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 38⟩, ⟨0, 38⟩, ⟨0, 17⟩], ⟨0, 58164⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 4⟩], ⟨6000, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 26⟩, ⟨0, 26⟩], ⟨0, 29292⟩⟩, [0, 1, 2, 3, 4, 5, 6], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 331⟩, ⟨26, 0⟩], ⟨0, 206328⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 399⟩, ⟨367, 0⟩, ⟨0, 662⟩, ⟨52, 0⟩], ⟨0, 412656⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 399⟩, ⟨95, 0⟩, ⟨494, 0⟩, ⟨0, 220⟩], ⟨0, 4656⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨38, 0⟩, ⟨0, 247⟩, ⟨68, 0⟩], ⟨0, 70128⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨9504, 0⟩⟩, [7], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨11, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 9936⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 11⟩, ⟨4, 0⟩, ⟨0, 30⟩], ⟨0, 16788⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 6504⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 252⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 5, 5, 5, 6, 6, 6], [7, 2, 2, 3, 3, 4, 5, 5, 5, 6, 6, 6], [2, 2, 3, 3, 4, 5, 5, 5, 6, 6, 6], [8, 9, 9, 4, 5, 5, 5, 6, 6, 6], [9, 9, 4, 5, 5, 5, 6, 6, 6], [10, 4, 5, 5, 5, 6, 6, 6], [4, 5, 5, 5, 6, 6, 6], [3, 3, 3, 11, 11, 11], [12, 13, 14, 14, 14], [13, 14, 14, 14], [14, 14, 14], [15, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨5, by decide⟩],
    14134775254479530674266518730466725143796031259634353582149403513779650560⟩,
  ⟨⟨⟨![6084, 7380, 7992, 9504, 12240], 12⟩, [⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 4], ![0, 7, 8, 9, 2], ![0, 10, 1, 2, 4], ![0, 10, 1, 6, 4], ![0, 10, 11, 1, 2], ![0, 10, 11, 9, 2], ![0, 10, 8, 2, 4], ![0, 10, 8, 9, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩], ⟨0, 35802⟩⟩, [0, 6], [1, 2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 6396⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3246⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 24108⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2460⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨14682, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27222, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12540, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 126⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 1, 1], [7, 7, 1, 1], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨17, by decide⟩],
    14134775254479530674266518730466725143793435111205086149906408590414970880⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0127_fast : w150D5Packet0127.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0127_checked : w150D5Packet0127.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0127_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0127_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0127) 96745881600000000 1086151680 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0128 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5562, 5670, 6660, 7896, 10212], 10⟩, [⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 4], ![0, 9, 8, 2, 4], ![0, 9, 1, 2, 4], ![0, 9, 1, 6, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1926, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1356⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3246⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2460⟩⟩, [3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨252, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2], [3, 1, 1, 2, 2, 2], [1, 1, 2, 2, 2], [2, 4, 4, 4], [4, 4, 4], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨25, by decide⟩],
    14134775254479530674266518730466725143793435111205086168335138265615040512⟩,
  ⟨⟨⟨![6162, 6630, 8652, 10776, 14580], 13⟩, [⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 456, 672, 888, 1128], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![513, 513, 672, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 5, 3, 4], ![0, 7, 1, 5, 6], ![0, 7, 8, 9, 1], ![0, 7, 10, 1, 6], ![0, 7, 10, 9, 1], ![0, 7, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 11, 3, 4], ![0, 7, 11, 12, 4], ![0, 7, 10, 6, 4], ![0, 7, 10, 12, 4]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨45396, 0⟩⟩, [0, 1, 2], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 32628⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨36228, 0⟩⟩, [3, 5], [4, 6]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨38052, 0⟩⟩, [3], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 2⟩], ⟨10968, 0⟩⟩, [3, 4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 21⟩], ⟨0, 18900⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 76⟩, ⟨0, 0⟩, ⟨323, 0⟩, ⟨0, 34⟩], ⟨151800, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨38, 0⟩, ⟨17, 0⟩], ⟨58164, 0⟩⟩, [7, 8, 11], [9, 10, 12]⟩,
      ⟨⟨![⟨437, 0⟩, ⟨361, 0⟩, ⟨399, 0⟩, ⟨357, 0⟩], ⟨953316, 0⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨44052, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 14112⟩⟩, [9, 10], [11, 12]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 5, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6], [4, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [8, 9, 9, 10, 10], [9, 9, 10, 10], [11, 12, 12], [12, 12], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨38, by decide⟩],
    14134775254479530674266518730466681587653065379511030269623191495145160704⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0128_fast : w150D5Packet0128.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0128_checked : w150D5Packet0128.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0128_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0128_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0128) 96745881600000000 280931328 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0129 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4263, 4581, 5976, 7392, 10188], 9⟩, [⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 456, 672, 888, 1128], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![513, 513, 660, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨43848, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨43848, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨5, by decide⟩],
    14134775254479530674266518730466659809581582439449368613648315861979627520⟩,
  ⟨⟨⟨![5610, 5886, 7992, 9708, 14004], 12⟩, [⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 456, 672, 888, 1128], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![456, 456, 672, 816, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![477, 477, 660, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 5, 6], ![0, 7, 8, 5, 6], ![0, 7, 8, 9, 6], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 6], ![0, 10, 8, 5, 6], ![0, 10, 8, 9, 6]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨85, 0⟩, ⟨0, 17⟩], ⟨35640, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨5, 0⟩, ⟨0, 1⟩], ⟨1560, 0⟩⟩, [0, 1, 2, 6, 7, 8], [3, 4, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 20460⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 17⟩, ⟨85, 0⟩, ⟨0, 17⟩], ⟨35640, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29856⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 2⟩], ⟨0, 6276⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29856⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 20460⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨7, 0⟩, ⟨2, 0⟩], ⟨6276, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 1, 1], [7, 7, 1, 1], [1, 8, 8], [8, 8], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨17, by decide⟩],
    14134775254479530674266518730466659809581582439449519729375765491603210240⟩,
  ⟨⟨⟨![3684, 3756, 5328, 6360, 9672], 8⟩, [⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 456, 672, 786, 1230], 1⟩, ⟨![456, 456, 672, 816, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![477, 477, 660, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 5⟩, ⟨2, 0⟩], ⟨96, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 1476⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 1476⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨21, by decide⟩],
    14134775254479530674266518730466648920545840969418688901388327675020443648⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0129_fast : w150D5Packet0129.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0129_checked : w150D5Packet0129.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0129_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0129_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0129) 96745881600000000 727833600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0130 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4050, 4854, 5352, 7260, 7284], 8⟩, [⟨![456, 648, 672, 912, 912], 1⟩, ⟨![552, 552, 672, 912, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 906, 906], 1⟩, ⟨![456, 660, 672, 906, 906], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 2]], [
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨17856, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 73536⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12336⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨25, by decide⟩],
    14134775254479530674266507038453887833430480910895612520542331023264841728⟩,
  ⟨⟨⟨![4128, 4896, 5304, 7224, 7248], 8⟩, [⟨![480, 660, 660, 900, 900], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 4], ![0, 5, 3, 7, 6], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 30420⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 17⟩], ⟨0, 27180⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨29, by decide⟩],
    14134775254479530674266507038453887833427884762466288438330258145218134016⟩,
  ⟨⟨⟨![4092, 4884, 5328, 7224, 7272], 8⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 4], ![0, 5, 3, 7, 6], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨34476, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩], ⟨22164, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 16⟩, ⟨0, 33⟩], ⟨0, 59628⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨33, by decide⟩],
    14134775254479530674266507038453887833427884762466363996193979661495042048⟩,
  ⟨⟨⟨![4074, 4878, 5352, 7236, 7260], 8⟩, [⟨![456, 660, 672, 906, 906], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![558, 558, 672, 906, 906], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 3], ![0, 7, 1, 4, 5]], [
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨0, 7752⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨53448, 0⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨2, by decide⟩],
    14134775254479530674266507038453887833427884762466345106728065775100231680⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0130_fast : w150D5Packet0130.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0130_checked : w150D5Packet0130.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0130_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0130_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0130) 96745881600000000 49019904 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0131 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5961, 6843, 7968, 10848, 11580], 12⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![558, 558, 660, 900, 924], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 3, 4], ![0, 7, 6, 3, 4], ![0, 10, 11, 2, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26520⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨21348, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10128⟩⟩, [3, 6, 7, 8], [4, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 21348⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩], ⟨31692, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 20472⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10128⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [2, 7, 7, 4, 4], [7, 7, 4, 4], [4, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨14, by decide⟩],
    14134775254479530674266507038453713608858617390402338162209239844335386624⟩,
  ⟨⟨⟨![5919, 6813, 8016, 10896, 11556], 12⟩, [⟨![456, 648, 672, 912, 912], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![552, 552, 672, 912, 912], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 1, 6, 7, 4], ![0, 1, 3, 7, 4], ![0, 1, 3, 8, 7], ![0, 9, 1, 2, 3], ![0, 9, 1, 3, 8], ![0, 9, 10, 1, 2], ![0, 11, 1, 2, 5], ![0, 11, 1, 6, 5], ![0, 11, 10, 1, 2]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 17328⟩⟩, [0, 1, 9], [2, 3, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10128⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨25152, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨21552, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3600, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨18, 0⟩, ⟨1, 0⟩], ⟨15024, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 82752⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨28752, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [2, 4, 7, 7, 7], [4, 7, 7, 7], [7, 7, 7], [1, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨26, by decide⟩],
    14134775254479530674266507038453713608858617390402319272743325957940576256⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0131_fast : w150D5Packet0131.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0131_checked : w150D5Packet0131.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0131_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0131_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0131) 96745881600000000 614117376 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0132 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3672, 4872, 5304, 7224, 7728], 8⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 660, 660, 900, 924], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨28188, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨1668, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 16968⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨0, by decide⟩],
    14134775254479530674266507038453713608858617390402338457356019123781369856⟩,
  ⟨⟨⟨![4086, 4866, 5304, 7224, 7320], 8⟩, [⟨![564, 564, 660, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 660, 900, 924], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 8⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 6900⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 16⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 29100⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 40320⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨4, by decide⟩],
    14134775254479530674266507038453713608856021241973070748394974596170776576⟩,
  ⟨⟨⟨![2304, 3288, 3312, 4512, 4584], 5⟩, [⟨![456, 660, 660, 900, 924], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨5, by decide⟩],
    14134775254479530674266507038453713608856021241973071043541753875616759808⟩,
  ⟨⟨⟨![4287, 4581, 5976, 8136, 9420], 9⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 2, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨20472, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨20472, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 31692⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26520⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨11, by decide⟩],
    14134775254479530674266507038453626496572685630155691538309737311673253888⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0132_fast : w150D5Packet0132.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0132_checked : w150D5Packet0132.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0132_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0132_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0132) 96745881600000000 132254208 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0133 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4251, 4545, 6012, 8172, 9420], 9⟩, [⟨![456, 456, 672, 912, 1104], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 1, 2, 5], ![0, 7, 1, 6, 5], ![0, 7, 8, 1, 6]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17328, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17328, 0⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨28752, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨28752, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [1, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨17, by decide⟩],
    14134775254479530674266507038453626496572685630155672648843823425278443520⟩,
  ⟨⟨⟨![3672, 4092, 5304, 7224, 8508], 8⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 4, 7], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩], ⟨38532, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨12012, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 27312⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨21, by decide⟩],
    14134775254479530674266507038453626496572685630155691833456516591119237120⟩,
  ⟨⟨⟨![2298, 2310, 3312, 4512, 5568], 5⟩, [⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨22, by decide⟩],
    14134775254479530674266507038453626496572685630155691851885246266319306752⟩,
  ⟨⟨⟨![2286, 2298, 3312, 4512, 5592], 5⟩, [⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![462, 462, 660, 900, 1116], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨23, by decide⟩],
    14134775254479530674266507038453582940429719750032368539359034247684816896⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0133_fast : w150D5Packet0133.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0133_checked : w150D5Packet0133.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0133_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0133_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0133) 96745881600000000 116577792 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0134 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5310, 5898, 7332, 10320, 10740], 11⟩, [⟨![456, 456, 672, 1008, 1008], 1⟩, ⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![456, 456, 672, 1002, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 648, 672, 912, 912], 1⟩, ⟨![552, 552, 672, 912, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 6, 4], ![0, 7, 10, 9, 4], ![0, 7, 1, 5, 6], ![0, 7, 10, 1, 6]], [
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨69504, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩], ⟨40464, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [0, 1, 2], [9, 10]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 69504⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 0⟩, ⟨120, 0⟩, ⟨0, 15⟩], ⟨50928, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨152, 0⟩, ⟨15, 0⟩], ⟨131856, 0⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨8, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩], ⟨40464, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨1, 0⟩], ⟨0, 4368⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨69504, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11424⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [9], [10]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2], [4, 5, 5, 6, 6, 7, 7], [5, 5, 6, 6, 7, 7], [8, 9, 9, 7, 7], [9, 9, 7, 7], [5, 7, 7], [7, 7], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨3, by decide⟩],
    14134775254479530674266501192447164285246944575662988407611247334210404352⟩,
  ⟨⟨⟨![3744, 3936, 5328, 7488, 8304], 8⟩, [⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 456, 672, 912, 1104], 1⟩, ⟨![456, 456, 672, 1002, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩, ⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 6252⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 8076⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 8076⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨7, by decide⟩],
    14134775254479530674266501192447077172961012815416341783711744801548271616⟩,
  ⟨⟨⟨![5571, 5817, 6060, 6072, 8880], 9⟩, [⟨![660, 660, 672, 672, 936], 1⟩, ⟨![621, 621, 672, 672, 1014], 1⟩, ⟨![617, 617, 676, 676, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![660, 660, 676, 676, 928], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 41⟩, ⟨41, 0⟩], ⟨0, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 41⟩], ⟨0, 28896⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩], ⟨31536, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩], ⟨2640, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨13, by decide⟩],
    14134775254479527535715721189205022221524729034586974808358819851862540288⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0134_fast : w150D5Packet0134.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0134_checked : w150D5Packet0134.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0134_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0134_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0134) 96745881600000000 2245370880 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0135 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6723, 7521, 8080, 8096, 12780], 12⟩, [⟨![621, 621, 672, 672, 1014], 1⟩, ⟨![570, 570, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![566, 566, 676, 676, 1116], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![617, 617, 676, 676, 1014], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨46, 0⟩], ⟨31584, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨47, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨54732, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39444, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 46⟩, ⟨46, 0⟩], ⟨0, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨39, 0⟩], ⟨23724, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨53, 0⟩], ⟨5172, 0⟩⟩, [4, 6, 7, 8], [5, 9, 10, 11]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨145, 0⟩, ⟨43, 0⟩, ⟨145, 0⟩], ⟨243084, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨39, 0⟩], ⟨0, 5172⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨143, 0⟩, ⟨92, 0⟩, ⟨92, 0⟩], ⟨237912, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [3, 6, 6, 5, 5], [6, 6, 5, 5], [5, 7, 7], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨25, by decide⟩],
    14134775254479527535715721189204935109238797274340328184459317319200407552⟩,
  ⟨⟨⟨![6222, 7354, 8080, 8096, 13448], 12⟩, [⟨![570, 570, 672, 672, 1116], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![566, 566, 676, 676, 1116], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨48, 0⟩], ⟨32928, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨28320, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩, ⟨48, 0⟩], ⟨0, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨29100, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨2484, 0⟩⟩, [4, 6, 7, 8], [5, 9, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩], ⟨121716, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨45, 0⟩], ⟨0, 2484⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨25, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩], ⟨59616, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [3, 6, 6, 5, 5], [6, 6, 5, 5], [5, 7, 7], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨8, by decide⟩],
    14134775254479527535715721189204891553095831394217004871933105300565917696⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0135_fast : w150D5Packet0135.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0135_checked : w150D5Packet0135.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0135_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0135_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0135) 96745881600000000 35311104 = true := by decide +kernel

end Goldbach.DS7.Finite

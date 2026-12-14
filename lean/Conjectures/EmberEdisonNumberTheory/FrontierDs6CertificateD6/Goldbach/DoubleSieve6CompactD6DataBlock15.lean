import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6ChambersPacket
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Data225Tables
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock5
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock6

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD6DataBlock15 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk041 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9362, 9454, 9500, 9890, 10280, 16314], 18⟩, [⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![1568, 1568, 1568, 1698, 1698, 2700], 3⟩, ⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![538, 538, 538, 538, 566, 882], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 1, 6, 7, 2, 5], ![0, 1, 6, 7, 8, 2], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 3440⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨16, by decide⟩],
    95361242991177196069576570681194765486761194499584944646086228604456871544638106729709568⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk041_checked :
    geometryD6Chunk041.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk042 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7929, 8183, 8609, 8786, 9354, 14739], 16⟩, [⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 1, 3, 4, 5], ![0, 9, 1, 3, 6, 5], ![0, 9, 1, 8, 6, 5], ![0, 12, 10, 3, 4, 5], ![0, 12, 10, 3, 6, 5], ![0, 12, 10, 11, 4, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 3, 6, 5], ![0, 12, 2, 7, 6, 5], ![0, 12, 2, 11, 4, 5], ![0, 12, 2, 7, 11, 5], ![0, 12, 2, 7, 11, 13]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 22⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 22⟩], ⟨0, 47808⟩⟩, [0, 4, 7, 10, 13], [1, 5, 8, 11, 14]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 88⟩], ⟨0, 165840⟩⟩, [0, 1, 7, 8], [2, 9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 44⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 78958⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨7924, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2134, 0⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨44, 0⟩], ⟨95616, 0⟩⟩, [4, 5, 10, 11], [6, 12]⟩,
      ⟨⟨![⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 88⟩], ⟨0, 165840⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 14⟩, ⟨0, 65⟩], ⟨0, 116758⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨14, 0⟩, ⟨58, 0⟩, ⟨0, 0⟩], ⟨46856, 0⟩⟩, [10, 11, 12], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 14⟩, ⟨0, 65⟩], ⟨0, 116758⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3238, 0⟩⟩, [13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨23428, 0⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩], ⟨31156, 0⟩⟩, [17], [18]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 1, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 5, 8, 8, 8, 9, 9, 9], [5, 8, 8, 8, 9, 9, 9], [8, 8, 8, 9, 9, 9], [0, 10, 11, 11, 11], [10, 11, 11, 11], [11, 11, 11], [12, 12], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨3, by decide⟩],
    95361242991177196069583310770705587976292083534788584287107897914580550665600674715140096⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk042_checked :
    geometryD6Chunk042.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk043 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9126, 9352, 9597, 9960, 10407, 16358], 18⟩, [⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 6, 5], ![0, 9, 2, 11, 4, 5], ![0, 9, 2, 7, 11, 5], ![0, 9, 2, 7, 11, 12], ![0, 13, 1, 2, 3, 6], ![0, 13, 1, 2, 7, 6], ![0, 13, 1, 8, 7, 6], ![0, 13, 9, 10, 3, 6], ![0, 13, 9, 2, 3, 6], ![0, 13, 9, 2, 7, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 15798⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 37800⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨20216, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨0, 20216⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 538⟩⟩, [0, 1, 2, 3], [13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨247, 0⟩, ⟨247, 0⟩, ⟨0, 420⟩, ⟨345, 0⟩, ⟨0, 616⟩], ⟨0, 139104⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨459, 0⟩, ⟨459, 0⟩, ⟨0, 1036⟩, ⟨1495, 0⟩, ⟨0, 1820⟩], ⟨0, 310408⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩], ⟨13744, 0⟩⟩, [4, 5, 6], [10, 11, 12]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨5152, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12], [13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨345, 0⟩, ⟨149, 0⟩, ⟨0, 420⟩, ⟨345, 0⟩, ⟨0, 616⟩], ⟨0, 139104⟩⟩, [5, 7], [6, 8]⟩,
      ⟨⟨![⟨851, 0⟩, ⟨67, 0⟩, ⟨0, 1036⟩, ⟨1495, 0⟩, ⟨0, 1820⟩], ⟨0, 310408⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨5, 0⟩, ⟨28, 0⟩], ⟨10696, 0⟩⟩, [7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨28, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩], ⟨13744, 0⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨65, 0⟩, ⟨28, 0⟩], ⟨44656, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 17894⟩⟩, [13, 17], [14, 18]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨9, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨40122, 0⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨0, 40122⟩⟩, [13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 17894⟩⟩, [16], [17, 18]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 10, 11, 11, 11, 8, 8, 8, 8, 8, 8], [10, 11, 11, 11, 8, 8, 8, 8, 8, 8], [11, 11, 11, 8, 8, 8, 8, 8, 8], [12, 12, 8, 8, 8, 8, 8, 8], [13, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8], [14, 15, 16, 16, 16], [15, 16, 16, 16], [16, 16, 16], [17, 17], [14], []],
    [VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨22, by decide⟩],
    95361242991177196069583310667861553143716705900103010377273491353159559063503032767479808⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk043_checked :
    geometryD6Chunk043.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk044 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8773, 8925, 9110, 9352, 9767, 15273], 17⟩, [⟨![538, 538, 552, 552, 566, 854], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![538, 538, 538, 538, 566, 882], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 3, 8, 4, 5], ![0, 1, 9, 6, 4, 5], ![0, 1, 9, 6, 7, 5], ![0, 1, 9, 10, 7, 5], ![0, 11, 3, 8, 4, 5], ![0, 12, 1, 8, 4, 5], ![0, 12, 1, 9, 4, 5], ![0, 12, 1, 9, 10, 5], ![0, 12, 11, 8, 4, 5]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩], ⟨0, 30912⟩⟩, [0, 8], [1, 2, 9, 10]⟩,
      ⟨⟨![⟨308, 0⟩, ⟨308, 0⟩, ⟨0, 667⟩, ⟨345, 0⟩, ⟨0, 0⟩], ⟨153664, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 88⟩], ⟨0, 75200⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩], ⟨27956, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 22144⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩], ⟨0, 30912⟩⟩, [1, 4, 9], [2, 5, 10]⟩,
      ⟨⟨![⟨0, 161⟩, ⟨0, 161⟩, ⟨0, 161⟩, ⟨0, 690⟩, ⟨0, 1950⟩], ⟨0, 1746688⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 88⟩], ⟨0, 75200⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1670⟩⟩, [7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 37⟩], ⟨0, 5878⟩⟩, [8, 9, 10], [11]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 4], [5, 1, 2, 2, 2, 3, 4, 4, 4, 4], [1, 2, 2, 2, 3, 4, 4, 4, 4], [6, 6, 6, 3, 4, 4, 4, 4], [5, 7, 3, 4, 4, 4, 4], [7, 3, 4, 4, 4, 4], [3, 4, 4, 4, 4], [8, 8, 8, 8], [0, 0, 9], [5, 9], [9], []],
    [VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨34, by decide⟩],
    95361242991177196069576570681194765483768039146331255469605082067053923920382756881694720⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk044_checked :
    geometryD6Chunk044.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk045 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5702, 5970, 6666, 6750, 7060, 11052], 12⟩, [⟨![464, 464, 566, 566, 612, 928], 1⟩, ⟨![487, 487, 566, 566, 566, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![464, 510, 566, 566, 566, 928], 1⟩, ⟨![464, 464, 566, 566, 640, 900], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 3, 4], ![0, 9, 10, 2, 3, 6], ![0, 9, 10, 2, 7, 6], ![0, 9, 10, 11, 2, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 6, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 41884⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 20942⟩⟩, [0, 1, 4, 7, 8], [2, 5, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 56980⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨43988, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 27438⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨54876, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [1, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨4, by decide⟩],
    95361242991177196069583310757850083646165404156482400960227769393621785342898261171634176⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk045_checked :
    geometryD6Chunk045.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk046 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6783, 7065, 7728, 7840, 8250, 12734], 14⟩, [⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![464, 464, 566, 566, 640, 900], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 3, 4, 8, 9], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 6, 5, 9], ![0, 10, 3, 4, 8, 9], ![0, 10, 3, 4, 5, 9], ![0, 10, 3, 6, 5, 9], ![0, 10, 11, 6, 5, 9], ![0, 12, 13, 2, 4, 5], ![0, 12, 10, 3, 4, 5], ![0, 12, 10, 3, 6, 5], ![0, 12, 10, 11, 6, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 3, 6, 5], ![0, 12, 2, 7, 3, 6]], [
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 20942⟩⟩, [0, 3, 4], [1, 5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 5486⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨10972, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1002, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨3056, 0⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 41884⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 55912⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 27956⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨30060, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨0, 25000⟩⟩, [6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩], ⟨0, 8960⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨37, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩], ⟨0, 52864⟩⟩, [10], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 28⟩], ⟨0, 30912⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨74, 0⟩, ⟨46, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨85120, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 60⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨0, 85120⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 420⟩, ⟨0, 1652⟩, ⟨1369, 0⟩, ⟨0, 1887⟩, ⟨0, 1036⟩], ⟨0, 1955968⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 420⟩, ⟨0, 420⟩, ⟨1369, 0⟩, ⟨0, 1887⟩, ⟨196, 0⟩], ⟨0, 595840⟩⟩, [14, 15], [16]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [5, 0, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [0, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [6, 7, 8, 9, 9, 9, 9, 9, 9, 9], [7, 8, 9, 9, 9, 9, 9, 9, 9], [8, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9], [10, 10, 10, 11, 11, 11], [12, 13, 14, 14, 14], [13, 14, 14, 14], [14, 14, 14], [15, 16], [16], []],
    [VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨21, by decide⟩],
    95361242991177196069583310757850083622220161330452887548378597094402926715338332032729088⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk046_checked :
    geometryD6Chunk046.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk047 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5948, 6202, 6582, 6750, 6919, 10799], 12⟩, [⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 7, 6], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 5, 6], ![0, 1, 8, 4, 5, 9], ![0, 10, 11, 8, 3, 6], ![0, 10, 1, 2, 3, 6], ![0, 10, 1, 2, 7, 6], ![0, 10, 1, 8, 3, 6]], [
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 28⟩], ⟨0, 13744⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨17168, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨20216, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨0, 27104⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨0, 20216⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨7, 0⟩], ⟨0, 762⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 37800⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨31, by decide⟩],
    95361242991177196069583310655006048789644783695767313638544190532981935113240690085068800⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk047_checked :
    geometryD6Chunk047.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk048 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6096, 6276, 6624, 6736, 6882, 10586], 12⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 9, 2, 3], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 15848⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 18896⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨7, 0⟩], ⟨0, 762⟩⟩, [1, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨28, 0⟩], ⟨49808, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 14⟩], ⟨1524, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 9448⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 6], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨41, by decide⟩],
    95361242991177196069576570668339261129696116941995558730875781246876299970120414199283712⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk048_checked :
    geometryD6Chunk048.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk049 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9057, 9964, 10140, 10354, 11429, 17456], 19⟩, [⟨![1392, 1642, 1642, 1642, 1698, 2784], 3⟩, ⟨![464, 501, 501, 566, 640, 928], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![1392, 1568, 1568, 1568, 1920, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 2, 6, 5, 7, 8], ![0, 2, 3, 5, 7, 8], ![0, 2, 3, 9, 7, 8], ![0, 2, 3, 9, 8, 10], ![0, 2, 3, 4, 5, 8], ![0, 2, 3, 4, 8, 10], ![0, 2, 11, 6, 7, 8], ![0, 2, 11, 9, 7, 8], ![0, 2, 11, 9, 8, 10], ![0, 1, 12, 11, 9, 10], ![0, 1, 2, 3, 4, 10], ![0, 1, 2, 3, 9, 10], ![0, 1, 2, 11, 9, 10]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2570, 0⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 111⟩, ⟨28, 0⟩], ⟨0, 31914⟩⟩, [0], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨566, 0⟩⟩, [1], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨7924, 0⟩⟩, [1], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 97⟩, ⟨0, 0⟩, ⟨0, 111⟩, ⟨0, 111⟩, ⟨14, 0⟩], ⟨0, 158592⟩⟩, [1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨65, 0⟩], ⟨36790, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨102, 0⟩⟩, [2], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨51, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [2, 3, 4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨74, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨88, 0⟩], ⟨39136, 0⟩⟩, [3, 8], [4, 9]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨14, 0⟩, ⟨0, 51⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 30160⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨31588, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨74, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨6305, 0⟩, ⟨0, 0⟩, ⟨3108, 0⟩, ⟨11322, 0⟩, ⟨0, 910⟩], ⟨10308480, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨455, 0⟩, ⟨0, 777⟩, ⟨0, 777⟩, ⟨0, 5661⟩, ⟨455, 0⟩], ⟨0, 3480360⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 6305⟩, ⟨0, 1554⟩, ⟨0, 1554⟩, ⟨0, 11322⟩, ⟨910, 0⟩], ⟨0, 10308480⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4], [5, 5, 6, 6, 7, 7, 7, 4, 4, 4, 4], [8, 9, 9, 7, 7, 7, 4, 4, 4, 4], [9, 9, 7, 7, 7, 4, 4, 4, 4], [10, 7, 7, 7, 4, 4, 4, 4], [7, 7, 7, 4, 4, 4, 4], [11, 11, 4, 4, 4, 4], [8, 4, 4, 4, 4], [4, 4, 4, 4], [12, 12, 12], [13, 14], [14], []],
    [VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨11, by decide⟩],
    95361242991177196069583310771107321721109060670729645631019674990056509604395336855453696⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk049_checked :
    geometryD6Chunk049.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk050 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7296, 7800, 8071, 8248, 8936, 13649], 15⟩, [⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 3], ![0, 7, 8, 3, 4, 5], ![0, 7, 8, 10, 4, 5], ![0, 7, 8, 10, 5, 11], ![0, 7, 8, 9, 3, 5], ![0, 7, 8, 9, 5, 11], ![0, 7, 2, 3, 4, 5], ![0, 7, 12, 10, 4, 5], ![0, 7, 12, 10, 5, 11], ![0, 7, 12, 2, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨7, 0⟩], ⟨12452, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨22, 0⟩], ⟨0, 11068⟩⟩, [0], [2, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 29⟩, ⟨0, 0⟩], ⟨0, 23428⟩⟩, [1], [2, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨147, 0⟩, ⟨1122, 0⟩, ⟨0, 161⟩, ⟨0, 667⟩, ⟨1430, 0⟩], ⟨1039876, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨22, 0⟩, ⟨7, 0⟩, ⟨29, 0⟩, ⟨22, 0⟩], ⟨47716, 0⟩⟩, [2], [5, 6]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 22⟩, ⟨15, 0⟩, ⟨0, 7⟩, ⟨0, 22⟩], ⟨0, 23428⟩⟩, [2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 21952⟩⟩, [2, 3, 4, 5, 6], [8, 9, 10]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨48576, 0⟩⟩, [3, 8], [4, 9]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨14, 0⟩, ⟨58, 0⟩, ⟨0, 0⟩], ⟨46856, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 105⟩, ⟨0, 0⟩, ⟨0, 259⟩, ⟨0, 1073⟩, ⟨154, 0⟩], ⟨0, 696820⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 105⟩, ⟨0, 0⟩, ⟨302, 0⟩, ⟨0, 512⟩, ⟨154, 0⟩], ⟨0, 77476⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 74⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 88⟩], ⟨0, 71760⟩⟩, [8, 9], [10]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 4, 4, 5, 6, 6, 6], [7, 8, 8, 5, 6, 6, 6], [8, 8, 5, 6, 6, 6], [9, 5, 6, 6, 6], [5, 6, 6, 6], [10, 10, 10], [7, 11], [11], []],
    [VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨3, by decide⟩],
    95361242991177196069583310770705587210044313101844155107934384339425958856231113623339008⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk050_checked :
    geometryD6Chunk050.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk051 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8971, 9493, 9611, 9974, 10601, 16150], 18⟩, [⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 4, 8, 9], ![0, 6, 7, 4, 9, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 2, 9, 5], ![0, 6, 7, 2, 9, 10], ![0, 6, 1, 2, 4, 5], ![0, 6, 11, 1, 2, 5], ![0, 6, 11, 2, 9, 5], ![0, 6, 11, 2, 9, 10], ![0, 12, 2, 3, 4, 5], ![0, 12, 7, 4, 8, 9], ![0, 12, 7, 4, 9, 5], ![0, 12, 7, 2, 4, 5], ![0, 12, 7, 2, 9, 5], ![0, 12, 7, 2, 9, 10], ![0, 12, 13, 3, 4, 5], ![0, 12, 13, 4, 8, 9], ![0, 12, 13, 4, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1670, 0⟩⟩, [0, 10], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨65, 0⟩], ⟨726, 0⟩⟩, [0], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 154⟩, ⟨0, 259⟩, ⟨259, 0⟩, ⟨814, 0⟩, ⟨0, 154⟩], ⟨290708, 0⟩⟩, [1, 11], [2, 12]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨37, 0⟩, ⟨0, 7⟩], ⟨13214, 0⟩⟩, [1, 2, 11, 12], [3, 13]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨44, 0⟩, ⟨0, 7⟩], ⟨17176, 0⟩⟩, [1, 2, 11, 12], [4, 5, 14, 15]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨74, 0⟩, ⟨0, 14⟩], ⟨84444, 0⟩⟩, [1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨9, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩, ⟨0, 14⟩], ⟨92368, 0⟩⟩, [1, 2, 3, 4, 5], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 107824⟩⟩, [1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨566, 0⟩⟩, [3, 6, 13], [4, 5, 7, 8, 9, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨22, 0⟩, ⟨0, 0⟩], ⟨12452, 0⟩⟩, [4, 14], [5, 15]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 60⟩, ⟨14, 0⟩], ⟨0, 76520⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨0, 42560⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨65, 0⟩], ⟨58742, 0⟩⟩, [10], [16, 17, 18]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 14⟩, ⟨0, 44⟩, ⟨0, 0⟩], ⟨0, 24904⟩⟩, [11, 12, 13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨48576, 0⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 48576⟩⟩, [17], [18]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 3, 4, 4, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 4, 4, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 0, 0, 0, 12, 12, 12], [2, 3, 4, 4, 13, 13, 13], [3, 4, 4, 13, 13, 13], [8, 8, 13, 13, 13], [9, 13, 13, 13], [13, 13, 13], [14, 14], [15], []],
    [VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨22, by decide⟩],
    95361242991177196069583310667861552377468935467158581198099977778004967254133471675678720⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk051_checked :
    geometryD6Chunk051.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk052 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9193, 9581, 9676, 9918, 10453, 15979], 18⟩, [⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 5, 7], ![0, 1, 6, 4, 8, 7], ![0, 1, 6, 9, 3, 4], ![0, 1, 6, 9, 4, 8], ![0, 1, 10, 6, 5, 7], ![0, 11, 2, 3, 4, 5], ![0, 12, 6, 3, 4, 5], ![0, 12, 6, 4, 5, 7], ![0, 12, 6, 4, 8, 7], ![0, 12, 6, 9, 3, 4], ![0, 12, 6, 9, 4, 8], ![0, 12, 11, 3, 4, 5], ![0, 12, 11, 4, 5, 7], ![0, 12, 11, 4, 8, 7], ![0, 12, 11, 13, 8, 7]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 71760⟩⟩, [0], [6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨34970, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨47344, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 102⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 88⟩], ⟨0, 97152⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨0, 518⟩, ⟨1887, 0⟩, ⟨0, 851⟩, ⟨616, 0⟩], ⟨680064, 0⟩⟩, [1], [4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 88⟩], ⟨0, 97152⟩⟩, [1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨98, 0⟩, ⟨765, 0⟩, ⟨0, 345⟩, ⟨616, 0⟩], ⟨680064, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨48576, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [4, 11], [5, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨538, 0⟩⟩, [7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 566⟩⟩, [8, 13], [9, 10, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩], ⟨7924, 0⟩⟩, [8], [11, 12]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨7532, 0⟩⟩, [8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 60⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 74⟩], ⟨0, 34352⟩⟩, [8, 9, 10, 11, 12], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨15848, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨60, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 9252⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 17176⟩⟩, [14, 15], [16]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 8, 8, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [8, 8, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [9, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [10, 10, 10, 10, 10, 10, 10, 10, 10], [11, 11, 12, 12, 13, 14, 14, 14], [15, 16, 16, 13, 14, 14, 14], [16, 16, 13, 14, 14, 14], [9, 13, 14, 14, 14], [13, 14, 14, 14], [11, 11, 11], [17, 18], [18], []],
    [VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨5, by decide⟩],
    95361242991177196069576570681194764717520268713386826290431568491899332111013195789893632⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk052_checked :
    geometryD6Chunk052.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk053 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6628, 7234, 7728, 7840, 8472, 12498], 14⟩, [⟨![464, 464, 566, 566, 640, 900], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 7, 8], ![0, 6, 2, 3, 8, 5], ![0, 6, 2, 7, 8, 9], ![0, 6, 2, 3, 4, 5], ![0, 6, 10, 3, 4, 5], ![0, 6, 10, 4, 8, 5], ![0, 6, 10, 4, 11, 8], ![0, 6, 10, 3, 7, 8], ![0, 6, 10, 3, 8, 5], ![0, 12, 1, 2, 4, 5], ![0, 12, 13, 4, 8, 5], ![0, 12, 13, 4, 11, 8], ![0, 12, 13, 1, 4, 5], ![0, 12, 6, 4, 8, 5], ![0, 12, 6, 4, 11, 8], ![0, 12, 6, 2, 8, 5], ![0, 12, 6, 2, 8, 9], ![0, 12, 6, 2, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2134, 0⟩⟩, [0, 10], [1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 32924⟩⟩, [0], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 0⟩], ⟨0, 15700⟩⟩, [1, 8], [2, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1030⟩⟩, [1, 2, 3, 16, 17], [4, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨15456, 0⟩⟩, [1, 2, 3], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 62800⟩⟩, [1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩], ⟨29876, 0⟩⟩, [4], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨7, 0⟩], ⟨0, 16462⟩⟩, [5, 10], [6, 7, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1030, 0⟩⟩, [5], [8, 9]⟩,
      ⟨⟨![⟨0, 105⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 814⟩, ⟨154, 0⟩], ⟨0, 410884⟩⟩, [6, 14], [7, 15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩, ⟨0, 7⟩], ⟨23672, 0⟩⟩, [6, 7, 14, 15], [8, 9, 16, 17]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨48576, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 62496⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨31400, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 7⟩], ⟨16462, 0⟩⟩, [14, 15], [18]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩, ⟨0, 0⟩], ⟨15700, 0⟩⟩, [16], [17]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 3, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 8, 0, 0, 0, 0, 0], [12, 13, 14, 14, 14, 14, 14], [13, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14], [10, 11, 11, 15], [11, 11, 15], [16, 4], [4], []],
    [VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨24, by decide⟩],
    95361242991177196069583310757850082855972390897508458369205083519248334905968770940928000⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk053_checked :
    geometryD6Chunk053.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk054 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6271, 6895, 7134, 7302, 7753, 11445], 13⟩, [⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 7, 8], ![0, 6, 2, 3, 8, 5], ![0, 6, 2, 7, 8, 9], ![0, 6, 1, 2, 3, 5], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 3, 7, 8], ![0, 10, 11, 3, 8, 5], ![0, 10, 11, 4, 12, 8], ![0, 10, 11, 4, 8, 5], ![0, 10, 2, 3, 7, 8], ![0, 10, 2, 3, 8, 5], ![0, 10, 2, 7, 8, 9], ![0, 10, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 538⟩⟩, [0, 5], [1, 2, 3, 4, 6, 7]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩], ⟨0, 28140⟩⟩, [0], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 14⟩], ⟨1712, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨0, 42560⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩], ⟨35672, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩], ⟨0, 20608⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨7, 0⟩], ⟨0, 5486⟩⟩, [5], [8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩, ⟨0, 14⟩], ⟨0, 37408⟩⟩, [5, 6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨23, 0⟩, ⟨0, 14⟩], ⟨0, 29876⟩⟩, [5, 6, 7, 8, 9], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 4724⟩⟩, [6, 10], [7, 11]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨7, 0⟩], ⟨0, 1720⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 154⟩, ⟨0, 259⟩, ⟨0, 0⟩, ⟨555, 0⟩, ⟨0, 154⟩], ⟨4772, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨0, 21952⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨538, 0⟩⟩, [10, 11, 12], [13]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 6, 6, 7, 7, 7, 8], [9, 10, 10, 7, 7, 7, 8], [10, 10, 7, 7, 7, 8], [11, 7, 7, 7, 8], [7, 7, 7, 8], [9, 12, 13], [12, 13], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨7, by decide⟩],
    95361242991177196069583310655006048023397013262822884459370676957827343303871128993267712⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk054_checked :
    geometryD6Chunk054.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk055 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6994, 7484, 7728, 7840, 8208, 12146], 14⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 8, 6, 7], ![0, 1, 8, 4, 6, 7], ![0, 1, 8, 4, 5, 7], ![0, 1, 8, 9, 4, 6], ![0, 1, 8, 10, 4, 5], ![0, 1, 8, 10, 9, 4], ![0, 11, 8, 4, 6, 7], ![0, 11, 8, 4, 5, 7], ![0, 11, 8, 9, 4, 6], ![0, 11, 8, 10, 4, 5], ![0, 11, 8, 10, 9, 4], ![0, 11, 12, 9, 4, 6], ![0, 11, 12, 4, 6, 7], ![0, 11, 12, 4, 5, 7], ![0, 11, 12, 13, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 18896⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨538, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 3440⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 18896⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 15064⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 10972⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 97⟩, ⟨28, 0⟩], ⟨0, 21944⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨14, 0⟩], ⟨4484, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨616, 0⟩, ⟨1036, 0⟩, ⟨0, 851⟩, ⟨0, 1369⟩, ⟨616, 0⟩], ⟨0, 19088⟩⟩, [4, 5], [7, 8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨7, 0⟩], ⟨0, 13214⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨30912, 0⟩⟩, [7, 12], [8, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨15848, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1670, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨60, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩], ⟨116048, 0⟩⟩, [9, 10], [12, 13]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨22988, 0⟩⟩, [9, 10, 11, 12, 13], [14]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 60⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 100592⟩⟩, [9, 10, 11, 12, 13], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 7532⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1670⟩⟩, [14], [15, 16, 17]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 23⟩], ⟨0, 42372⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 37⟩], ⟨0, 50296⟩⟩, [15, 16], [17]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 7, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3], [9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3], [10, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3], [11, 12, 13, 13, 14, 15, 15, 15], [12, 13, 13, 14, 15, 15, 15], [16, 16, 14, 15, 15, 15], [10, 14, 15, 15, 15], [14, 15, 15, 15], [17, 17, 17], [18, 19], [19], []],
    [VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨25, by decide⟩],
    95361242991177196069576570668339260363448346509051129551702267671721708160750853107482624⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk055_checked :
    geometryD6Chunk055.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk056 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4696, 5436, 5492, 5632, 6002, 8742], 10⟩, [⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 552, 552, 566, 640, 826], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![464, 552, 552, 566, 566, 900], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨23, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨42560, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 74⟩, ⟨0, 14⟩], ⟨0, 39136⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 74⟩, ⟨0, 14⟩], ⟨0, 39136⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨2748, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨30, by decide⟩],
    95361242991177196069583307363996933380984928952884519344669666992355612036711402296049664⟩,
  ⟨⟨⟨![5920, 6540, 6624, 6750, 7060, 10306], 12⟩, [⟨![538, 552, 552, 566, 566, 826], 1⟩, ⟨![464, 552, 552, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 566, 640, 826], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 10, 6, 3, 4], ![0, 9, 10, 6, 7, 4], ![0, 9, 10, 11, 7, 4], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨7, 0⟩, ⟨0, 37⟩, ⟨0, 7⟩], ⟨0, 37600⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨7, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 29872⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 74⟩, ⟨0, 14⟩], ⟨0, 75200⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 33316⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 7⟩], ⟨0, 24904⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 17176⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨74, 0⟩, ⟨0, 0⟩], ⟨34352, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 15456⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨74, 0⟩, ⟨0, 14⟩], ⟨26428, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨40, by decide⟩],
    95361242991177196069576567377330145721036262199112764437001257706249976893591126410264576⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk056_checked :
    geometryD6Chunk056.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk057 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5864, 6624, 6708, 6750, 7088, 10166], 12⟩, [⟨![464, 566, 566, 566, 566, 872], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![464, 552, 552, 566, 566, 900], 1⟩, ⟨![538, 552, 552, 566, 566, 826], 1⟩, ⟨![464, 552, 552, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![464, 566, 566, 566, 640, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 6, 5], ![0, 10, 1, 9, 4, 5], ![0, 10, 11, 9, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 7⟩], ⟨0, 24904⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 74⟩, ⟨0, 14⟩], ⟨0, 56304⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6496⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨56304, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩], ⟨24904, 0⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨49808, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨9, by decide⟩],
    95361242991177196069360887803992940602678926078416607391612160550869652313742297528270848⟩,
  ⟨⟨⟨![9502, 10431, 10565, 10874, 15159, 15469], 20⟩, [⟨![464, 538, 538, 566, 747, 747], 1⟩, ⟨![1392, 1568, 1568, 1568, 2352, 2352], 3⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 515, 515, 566, 770, 770], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![464, 552, 552, 552, 740, 740], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4], ![0, 6, 7, 8, 9, 10], ![0, 11, 1, 2, 3, 4], ![0, 11, 6, 2, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 74⟩], ⟨0, 97136⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [0], [6, 7]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨46, 0⟩, ⟨0, 28⟩], ⟨0, 14336⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 357⟩, ⟨0, 357⟩, ⟨1173, 0⟩, ⟨0, 518⟩], ⟨0, 107160⟩⟩, [1], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨50400, 0⟩⟩, [1, 2, 3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨74, 0⟩, ⟨0, 28⟩], ⟨29568, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨0, 296⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨74, 0⟩, ⟨0, 28⟩], ⟨29568, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2032⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1], [2, 2, 2, 3, 4, 4], [5, 5, 6, 4, 4], [7, 6, 4, 4], [6, 4, 4], [4, 4], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨17, by decide⟩],
    95361242991177196069583310771107309461141810695568401990133856088755859884178698223484928⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk057_checked :
    geometryD6Chunk057.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk058 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5788, 6184, 6272, 6316, 9232, 9408], 12⟩, [⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![1392, 1568, 1568, 1568, 2352, 2352], 3⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨18, by decide⟩],
    95361242991177196069583310771132417868083357418623745147826686754420269301452954734166016⟩,
  ⟨⟨⟨![9539, 10278, 10486, 11018, 15022, 15657], 20⟩, [⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 501, 501, 566, 770, 798], 1⟩, ⟨![464, 515, 515, 566, 770, 770], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 3, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 6, 7, 3, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 10, 6, 7, 3], ![0, 9, 10, 6, 3, 4], ![0, 9, 10, 11, 6, 4], ![0, 12, 2, 3, 4, 5], ![0, 12, 9, 3, 4, 5], ![0, 12, 9, 10, 3, 4], ![0, 12, 9, 10, 11, 4], ![0, 12, 9, 10, 11, 13]], [
      ⟨⟨![⟨65, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨116, 0⟩, ⟨28, 0⟩], ⟨130368, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3368, 0⟩⟩, [0, 1, 2, 3, 10], [4, 5, 6, 7, 8, 9, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩], ⟨88552, 0⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 29⟩, ⟨0, 7⟩], ⟨0, 25052⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 58⟩, ⟨0, 14⟩], ⟨0, 50104⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩], ⟨71560, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩], ⟨71560, 0⟩⟩, [4, 5, 7], [6, 8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨74, 0⟩, ⟨23, 0⟩], ⟨121368, 0⟩⟩, [4, 5, 6, 11], [7, 8, 9, 12, 13]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩], ⟨41400, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩, ⟨23, 0⟩], ⟨121368, 0⟩⟩, [7, 8, 12], [9, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩, ⟨37, 0⟩], ⟨138360, 0⟩⟩, [10], [14]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩, ⟨23, 0⟩], ⟨91208, 0⟩⟩, [11, 12, 13], [14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8], [6, 7, 7, 7, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8], [6, 9, 8, 8, 8, 8, 8], [9, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8], [1, 1, 1, 10], [7, 7, 11], [9, 11], [11], []],
    [VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨4, by decide⟩],
    95361242991177196069583310771107309461144733698843063795970263419735666222549876497973248⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk058_checked :
    geometryD6Chunk058.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk059 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7755, 8049, 8211, 8710, 12122, 12753], 16⟩, [⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 501, 501, 566, 770, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨116, 0⟩, ⟨0, 37⟩], ⟨115288, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨181, 0⟩, ⟨28, 0⟩], ⟨232288, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨58, 0⟩, ⟨14, 0⟩], ⟨50104, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩], ⟨25052, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨9, by decide⟩],
    95361242991177196069583310771132417868086280421898406953663094085400075639824133008654336⟩,
  ⟨⟨⟨![8221, 8548, 8830, 9464, 13008, 13129], 17⟩, [⟨![464, 515, 515, 566, 770, 770], 1⟩, ⟨![464, 501, 501, 566, 784, 784], 1⟩, ⟨![464, 464, 538, 566, 784, 784], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![1002, 1002, 1002, 1132, 1531, 1531], 2⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![464, 501, 501, 566, 770, 798], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 4, 5], ![0, 1, 3, 4, 8, 9], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 5, 6, 9], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 5, 6], ![0, 10, 2, 7, 4, 5], ![0, 10, 11, 7, 4, 5]], [
      ⟨⟨![⟨0, 102⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 163360⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨125, 0⟩, ⟨74, 0⟩], ⟨213168, 0⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 125⟩, ⟨0, 74⟩], ⟨0, 213168⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨79968, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨88, 0⟩, ⟨0, 0⟩], ⟨79968, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨24904, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨79968, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 6], [1, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨19, by decide⟩],
    95361242991177196069583310771107309461144732985219217442990481346917710026477495394500608⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk059_checked :
    geometryD6Chunk059.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk060 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9295, 9413, 9649, 10538, 14576, 14929], 19⟩, [⟨![1466, 1466, 1466, 1698, 2352, 2352], 3⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 501, 501, 566, 770, 798], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![464, 501, 501, 566, 784, 784], 1⟩, ⟨![464, 464, 538, 566, 784, 784], 1⟩, ⟨![1002, 1002, 1002, 1132, 1531, 1531], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 3, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 10, 11, 7, 3], ![0, 9, 10, 6, 7, 3], ![0, 9, 10, 6, 3, 4], ![0, 9, 6, 7, 8, 5], ![0, 9, 6, 7, 3, 5], ![0, 9, 6, 3, 4, 5]], [
      ⟨⟨![⟨37, 0⟩, ⟨58, 0⟩, ⟨58, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩], ⟨132640, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨58, 0⟩, ⟨58, 0⟩, ⟨95, 0⟩, ⟨37, 0⟩], ⟨157544, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 133200⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 37⟩], ⟨0, 132640⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 95⟩, ⟨0, 37⟩], ⟨0, 157544⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 44⟩, ⟨0, 58⟩, ⟨0, 95⟩, ⟨0, 37⟩], ⟨0, 157544⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 37⟩], ⟨0, 132640⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨51, 0⟩, ⟨79, 0⟩, ⟨153, 0⟩, ⟨0, 0⟩], ⟨181888, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨24904, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [4, 4, 5, 5, 5], [6, 5, 5, 5], [5, 5, 5], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨29, by decide⟩],
    95361242991177196069583310771132417868086279708274560600683312012582119443751751905181696⟩,
  ⟨⟨⟨![6709, 7084, 7408, 7622, 10332, 11245], 14⟩, [⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 4, 5, 8], ![0, 6, 7, 4, 8, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨0, 21952⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨37, 0⟩, ⟨14, 0⟩], ⟨3248, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨102, 0⟩, ⟨14, 0⟩], ⟨105168, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨51, 0⟩, ⟨7, 0⟩], ⟨37504, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨4, by decide⟩],
    95361242991177196069583310771107309461144733743444554193028974401606646309043606103523328⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk060_checked :
    geometryD6Chunk060.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk061 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7755, 7968, 8292, 8710, 11960, 12915], 16⟩, [⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 5, 7], ![0, 1, 6, 4, 7, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩, ⟨14, 0⟩], ⟨25200, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 29⟩, ⟨0, 29⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨0, 33020⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨51, 0⟩, ⟨14, 0⟩], ⟨25200, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 51⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨0, 53440⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨9, by decide⟩],
    95361242991177196069583310771132417868086280466499897350721805067271055726317862614204416⟩,
  ⟨⟨⟨![6785, 7295, 7496, 7738, 10476, 10610], 14⟩, [⟨![464, 538, 538, 566, 747, 747], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 552, 552, 552, 740, 740], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 8, 4], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨296, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨50400, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 51⟩, ⟨14, 0⟩], ⟨0, 21656⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 7⟩, ⟨0, 44⟩, ⟨14, 0⟩], ⟨0, 10680⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨14, by decide⟩],
    95361242991177196069583310770705574950077063126682911467048565438125309136014474991370240⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk061_checked :
    geometryD6Chunk061.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk062 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7787, 8209, 8521, 8884, 11921, 12278], 16⟩, [⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 6, 4], ![0, 1, 8, 9, 6, 4], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 3, 4, 5, 11]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 29⟩, ⟨0, 0⟩], ⟨0, 23428⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨79, 0⟩, ⟨0, 23⟩], ⟨30360, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩], ⟨41400, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 35880⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩], ⟨0, 63352⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 23⟩], ⟨0, 13544⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 102⟩, ⟨0, 23⟩], ⟨0, 135112⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩, ⟨23, 0⟩], ⟨91208, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 23⟩], ⟨0, 113160⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [4, 5, 2, 2, 2, 2], [5, 2, 2, 2, 2], [2, 2, 2, 2], [6, 6, 7], [8, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨2, by decide⟩],
    95361242991177196069583310770705574950079986129957573272884972769105115474385653265858560⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk062_checked :
    geometryD6Chunk062.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk063 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8362, 8548, 8971, 9464, 12867, 12988], 17⟩, [⟨![501, 501, 538, 566, 747, 747], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 464, 538, 566, 784, 784], 1⟩, ⟨![1002, 1002, 1002, 1132, 1531, 1531], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 9, 2, 7], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 5, 7], ![0, 10, 8, 9, 2, 7], ![0, 10, 8, 2, 4, 5], ![0, 10, 8, 2, 5, 7], ![0, 10, 11, 9, 2, 7]], [
      ⟨⟨![⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨74, 0⟩], ⟨61440, 0⟩⟩, [0, 1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 21⟩, ⟨37, 0⟩], ⟨19744, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨37, 0⟩], ⟨44648, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩], ⟨0, 30720⟩⟩, [3, 6], [4, 5, 7, 8]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨7, 0⟩, ⟨0, 14⟩, ⟨30, 0⟩, ⟨37, 0⟩], ⟨55624, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [1, 3, 3, 3, 3], [3, 3, 3, 3], [4, 4, 5], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨12, by decide⟩],
    95361242991177196069583310770705574950079985416333726919905190696287159278313272162385920⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk063_checked :
    geometryD6Chunk063.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk064 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6871, 7033, 7519, 7724, 10200, 11053], 14⟩, [⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 6, 4, 7], ![0, 1, 6, 4, 8, 7], ![0, 9, 6, 4, 8, 7], ![0, 9, 10, 6, 4, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 4], ![0, 10, 2, 6, 4, 7], ![0, 10, 11, 2, 3, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35880, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨23428, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 7⟩], ⟨0, 148⟩⟩, [0, 1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3368⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 29⟩, ⟨0, 0⟩], ⟨0, 23428⟩⟩, [4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨65, 0⟩, ⟨14, 0⟩], ⟨47152, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨65, 0⟩, ⟨7, 0⟩], ⟨59456, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 65⟩, ⟨0, 14⟩], ⟨0, 47152⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 4, 4, 4, 4], [1, 2, 3, 3, 4, 4, 4, 4], [2, 3, 3, 4, 4, 4, 4], [3, 3, 4, 4, 4, 4], [4, 5, 5, 5, 5], [5, 5, 5, 5], [6, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨22, by decide⟩],
    95361242991177196069583310770705574950079986174559063669943683750976095560879382871408640⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk064_checked :
    geometryD6Chunk064.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk065 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11562, 12312, 12636, 13008, 16245, 20637], 24⟩, [⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![1392, 1568, 1568, 1568, 1920, 2784], 3⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 501, 501, 566, 640, 928], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 5, 6], ![0, 1, 8, 7, 5, 6], ![0, 9, 10, 5, 11, 6], ![0, 9, 10, 5, 11, 12], ![0, 9, 10, 7, 5, 6], ![0, 9, 8, 7, 5, 6], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 5, 6], ![0, 13, 14, 5, 11, 6], ![0, 13, 14, 5, 11, 12], ![0, 13, 14, 15, 4, 5], ![0, 13, 14, 15, 5, 12], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 5, 6], ![0, 13, 2, 7, 5, 6], ![0, 13, 10, 5, 11, 6], ![0, 13, 10, 5, 11, 12], ![0, 13, 10, 7, 5, 6]], [
      ⟨⟨![⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩], ⟨0, 5872⟩⟩, [0, 8, 14], [1, 9, 15]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨22, 0⟩], ⟨0, 5872⟩⟩, [0, 1, 14, 15], [2, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨29, 0⟩, ⟨43, 0⟩, ⟨22, 0⟩], ⟨61552, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨1800, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨0, 21952⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨88, 0⟩, ⟨0, 0⟩], ⟨79968, 0⟩⟩, [4, 8, 9, 10, 17], [5, 11, 12, 13, 18]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 79968⟩⟩, [4, 5, 8, 9, 10, 11, 12, 13, 17, 18], [6, 14, 15, 16, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 37⟩], ⟨0, 110504⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨3368, 0⟩⟩, [8, 9, 12], [10, 11, 13]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨28, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨37, 0⟩], ⟨0, 35320⟩⟩, [8, 9, 10, 11, 12, 13], [17, 18, 19]⟩,
      ⟨⟨![⟨93, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨35320, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨172, 0⟩, ⟨65, 0⟩], ⟨138952, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [0, 9, 9, 5, 5, 6, 6, 6, 10, 10, 10], [9, 9, 5, 5, 6, 6, 6, 10, 10, 10], [5, 11, 11, 6, 6, 6, 10, 10, 10], [11, 11, 6, 6, 6, 10, 10, 10], [9, 6, 6, 6, 10, 10, 10], [6, 6, 6, 10, 10, 10], [0, 1, 12, 12, 12], [1, 12, 12, 12], [12, 12, 12], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨4, by decide⟩],
    95361242991177196069583310771107309461144733743618778764243457787583040654482359386636288⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk065_checked :
    geometryD6Chunk065.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk066 : List (ChamberPacket 5) := [
  ⟨⟨⟨![13654, 14080, 14404, 15184, 19153, 24325], 28⟩, [⟨![1466, 1466, 1466, 1698, 1920, 2784], 3⟩, ⟨![508, 508, 508, 508, 640, 928], 1⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![1392, 1568, 1568, 1568, 1920, 2784], 3⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![464, 501, 501, 566, 640, 928], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 4], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 2, 9, 4, 10, 5], ![0, 2, 9, 4, 10, 11], ![0, 2, 9, 3, 4, 5], ![0, 2, 12, 9, 10, 11], ![0, 13, 14, 15, 8, 4], ![0, 13, 14, 15, 4, 11], ![0, 13, 14, 7, 8, 4], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 4, 10, 5], ![0, 13, 14, 4, 10, 11], ![0, 13, 6, 7, 8, 4], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 9, 4, 10, 5], ![0, 13, 9, 4, 10, 11], ![0, 13, 9, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨72, 0⟩, ⟨57, 0⟩, ⟨43, 0⟩, ⟨0, 22⟩], ⟨73296, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨137, 0⟩, ⟨58, 0⟩], ⟨104400, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨116, 0⟩, ⟨79, 0⟩, ⟨153, 0⟩, ⟨0, 0⟩], ⟨181888, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨22, 0⟩], ⟨0, 73296⟩⟩, [1, 10, 14], [2, 11, 15]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 29⟩, ⟨0, 57⟩, ⟨0, 43⟩, ⟨22, 0⟩], ⟨0, 73296⟩⟩, [1, 2, 14, 15], [3, 16]⟩,
      ⟨⟨![⟨5135, 0⟩, ⟨0, 4029⟩, ⟨0, 1883⟩, ⟨5069, 0⟩, ⟨2146, 0⟩], ⟨3862800, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 5135⟩, ⟨5135, 0⟩, ⟨777, 0⟩, ⟨0, 5069⟩, ⟨0, 2146⟩], ⟨0, 3862800⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4582⟩, ⟨0, 3509⟩, ⟨0, 33⟩, ⟨1073, 0⟩], ⟨0, 3285760⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨158, 0⟩, ⟨121, 0⟩, ⟨121, 0⟩, ⟨0, 37⟩], ⟨181144, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩], ⟨4936, 0⟩⟩, [8, 10, 11], [9, 12, 13]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 153⟩, ⟨0, 0⟩], ⟨0, 181888⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 121⟩, ⟨37, 0⟩], ⟨0, 181144⟩⟩, [8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 51⟩, ⟨0, 79⟩, ⟨0, 153⟩, ⟨0, 0⟩], ⟨0, 181888⟩⟩, [8, 9, 10, 11, 12, 13, 17, 18], [14, 15, 16, 19]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨0, 65⟩, ⟨0, 121⟩, ⟨0, 121⟩, ⟨37, 0⟩], ⟨0, 181144⟩⟩, [8, 9, 10, 11, 12, 13], [17, 18, 19]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨153, 0⟩, ⟨0, 0⟩], ⟨181888, 0⟩⟩, [12, 17], [13, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨172, 0⟩, ⟨65, 0⟩], ⟨138952, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13], [10, 10, 11, 11, 12, 12, 12, 13, 13, 13], [3, 9, 9, 12, 12, 12, 13, 13, 13], [9, 9, 12, 12, 12, 13, 13, 13], [14, 12, 12, 12, 13, 13, 13], [12, 12, 12, 13, 13, 13], [3, 4, 15, 15, 15], [4, 15, 15, 15], [15, 15, 15], [14, 12], [12], []],
    [VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨12, by decide⟩],
    95361242991177196069583310771132417868086280466674121921936288453247450071756615897317376⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk066_checked :
    geometryD6Chunk066.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk067 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9868, 10192, 10678, 10976, 13279, 17007], 20⟩, [⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 4], ![0, 1, 8, 3, 7, 4], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 10, 13, 2, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 2, 7, 4], ![0, 9, 14, 13, 12, 5], ![0, 9, 14, 13, 2, 5], ![0, 9, 14, 2, 6, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 3, 7, 4], ![0, 15, 8, 3, 7, 4], ![0, 15, 9, 10, 11, 4], ![0, 15, 9, 10, 7, 4], ![0, 15, 9, 3, 7, 4]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 21952⟩⟩, [0, 4, 5, 6, 7, 8, 9, 13], [1, 10, 11, 12, 14]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [0, 1, 13, 14], [2, 15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨23428, 0⟩⟩, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [3, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 11⟩], ⟨0, 59000⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨43, 0⟩, ⟨0, 7⟩], ⟨15700, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨58, 0⟩, ⟨11, 0⟩], ⟨59000, 0⟩⟩, [4, 6, 7, 10, 11, 12], [5, 8, 9, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 14⟩, ⟨0, 58⟩, ⟨0, 0⟩], ⟨0, 46856⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨617, 0⟩, ⟨0, 308⟩, ⟨0, 98⟩, ⟨0, 406⟩, ⟨407, 0⟩], ⟨121336, 0⟩⟩, [4, 5], [8, 9]⟩,
      ⟨⟨![⟨617, 0⟩, ⟨0, 308⟩, ⟨1332, 0⟩, ⟨1024, 0⟩, ⟨407, 0⟩], ⟨1700056, 0⟩⟩, [4, 5, 6, 7, 8, 9], [13, 14, 15]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩], ⟨12144, 0⟩⟩, [6, 10], [7, 11]⟩,
      ⟨⟨![⟨1233, 0⟩, ⟨0, 308⟩, ⟨518, 0⟩, ⟨2146, 0⟩, ⟨407, 0⟩], ⟨2183000, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨0, 14⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨22, 0⟩], ⟨96048, 0⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨0, 0⟩, ⟨0, 130⟩, ⟨0, 158⟩, ⟨0, 37⟩], ⟨0, 228272⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨40848, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 28⟩, ⟨130, 0⟩, ⟨130, 0⟩, ⟨37, 0⟩], ⟨184368, 0⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [5, 6, 6, 7, 7, 0, 0, 0, 8, 8, 8, 2, 2, 2, 2], [6, 6, 7, 7, 0, 0, 0, 8, 8, 8, 2, 2, 2, 2], [9, 5, 5, 0, 0, 0, 8, 8, 8, 2, 2, 2, 2], [5, 5, 0, 0, 0, 8, 8, 8, 2, 2, 2, 2], [10, 0, 0, 0, 8, 8, 8, 2, 2, 2, 2], [0, 0, 0, 8, 8, 8, 2, 2, 2, 2], [9, 11, 5, 5, 5, 2, 2, 2, 2], [11, 5, 5, 5, 2, 2, 2, 2], [5, 5, 5, 2, 2, 2, 2], [0, 1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [2, 2, 2, 2], [12, 12, 12], [13, 14], [14], []],
    [VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨8, by decide⟩],
    95361242991177196069583310770705574950079986174733288241158167136952489906318136154521600⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk067_checked :
    geometryD6Chunk067.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk068 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8344, 9011, 9087, 9450, 12578, 12730], 17⟩, [⟨![492, 538, 538, 566, 733, 733], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 538, 538, 566, 747, 747], 1⟩, ⟨![464, 552, 552, 552, 740, 740], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 1, 8, 9, 3, 6], ![0, 10, 1, 7, 6, 5], ![0, 10, 1, 8, 7, 6], ![0, 10, 1, 8, 9, 6], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 74⟩, ⟨28, 0⟩], ⟨0, 35472⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨56, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨36288, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨296, 0⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨19, 0⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨36288, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨42, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩], ⟨35696, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨21, 0⟩, ⟨0, 7⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨296, 0⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨42, 0⟩, ⟨51, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨72352, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [2, 2, 6], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨1, by decide⟩],
    95361242991177196069583310667861540117501685491997337557214158876704317533916833043709952⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk068_checked :
    geometryD6Chunk068.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk069 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10965, 11544, 11680, 12294, 16069, 16648], 22⟩, [⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 6, 7, 5, 8], ![0, 1, 6, 4, 9, 8], ![0, 1, 6, 4, 5, 8], ![0, 10, 1, 2, 3, 5], ![0, 10, 1, 2, 7, 5], ![0, 10, 1, 7, 5, 8], ![0, 10, 11, 2, 3, 5], ![0, 10, 11, 2, 7, 5], ![0, 10, 11, 12, 2, 7], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 14, 2, 6, 7], ![0, 13, 14, 12, 2, 7], ![0, 13, 11, 2, 3, 5], ![0, 13, 11, 2, 7, 5], ![0, 13, 11, 12, 2, 7]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 5⟩, ⟨51, 0⟩, ⟨74, 0⟩, ⟨9, 0⟩], ⟨66008, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨74, 0⟩, ⟨9, 0⟩], ⟨66008, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3368⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 14, 15], [6, 7, 8, 9, 10, 11, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨0, 16200⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 42⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 35696⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨46, 0⟩, ⟨0, 19⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨30312, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 74⟩, ⟨0, 9⟩], ⟨0, 102072⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨23, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩, ⟨23, 0⟩], ⟨113160, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩, ⟨23, 0⟩], ⟨113160, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 63352⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨14, 0⟩], ⟨61264, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨22, 0⟩, ⟨0, 0⟩], ⟨12452, 0⟩⟩, [9, 12, 17], [10, 13, 14, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨28, 0⟩, ⟨65, 0⟩, ⟨0, 23⟩], ⟨8408, 0⟩⟩, [9, 10, 17, 18], [11, 19]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨42, 0⟩, ⟨79, 0⟩, ⟨0, 9⟩], ⟨55560, 0⟩⟩, [12, 13, 14], [15, 16]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨46, 0⟩, ⟨0, 19⟩, ⟨0, 79⟩, ⟨9, 0⟩], ⟨0, 19496⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 102⟩, ⟨0, 14⟩], ⟨0, 133024⟩⟩, [15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [7, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [11, 12, 10, 10, 10, 10, 10, 10, 10, 10], [12, 10, 10, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10, 10, 10], [11, 11, 13, 13, 2, 2, 2], [14, 13, 13, 2, 2, 2], [13, 13, 2, 2, 2], [2, 15, 15, 15], [15, 15, 15], [11, 12], [12], []],
    [VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨21, by decide⟩],
    95361242991177196069583310667861540117504608495271999363050566207684123872288011318198272⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk069_checked :
    geometryD6Chunk069.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk070 : List (ChamberPacket 5) := [
  ⟨⟨⟨![12175, 12426, 12622, 13440, 17743, 17994], 24⟩, [⟨![515, 515, 538, 566, 733, 733], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1568, 1568, 1568, 1698, 2199, 2199], 3⟩, ⟨![1002, 1002, 1002, 1132, 1531, 1531], 2⟩, ⟨![501, 501, 538, 566, 747, 747], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 3, 7, 8, 9], ![0, 1, 3, 7, 10, 9], ![0, 1, 3, 10, 6, 5], ![0, 1, 3, 10, 9, 5], ![0, 1, 3, 4, 8, 9], ![0, 1, 3, 4, 9, 5], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 12, 2, 4, 5], ![0, 13, 12, 2, 4, 5], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 4, 8, 9], ![0, 13, 1, 4, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1568, 0⟩⟩, [0, 2, 8], [1, 3, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨21, 0⟩, ⟨0, 23⟩], ⟨0, 16496⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨41400, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2032, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨46, 0⟩], ⟨11040, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 42⟩, ⟨46, 0⟩], ⟨0, 25024⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 46⟩, ⟨19, 0⟩, ⟨42, 0⟩, ⟨0, 46⟩], ⟨0, 47104⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1568⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 42⟩, ⟨46, 0⟩], ⟨32992, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 36064⟩⟩, [8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨14, 0⟩, ⟨0, 30⟩, ⟨0, 37⟩], ⟨0, 55624⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩], ⟨0, 30720⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨74, 0⟩], ⟨61440, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3], [0, 4, 4, 5, 5, 2, 2, 2, 3, 3, 3, 3], [4, 4, 5, 5, 2, 2, 2, 3, 3, 3, 3], [6, 7, 7, 2, 2, 2, 3, 3, 3, 3], [7, 7, 2, 2, 2, 3, 3, 3, 3], [8, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 3, 9, 9, 9, 9], [3, 9, 9, 9, 9], [9, 9, 9, 9], [10, 10, 10], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨36, by decide⟩],
    95361242991177196069583310667861540117504607781648153010070784134866167676215630214725632⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk070_checked :
    geometryD6Chunk070.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk071 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8105, 8313, 8521, 8884, 11499, 12278], 16⟩, [⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 3, 4, 9], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 7, 4], ![0, 10, 11, 7, 4, 5], ![0, 10, 1, 7, 4, 5], ![0, 10, 1, 8, 4, 9], ![0, 10, 1, 8, 7, 4]], [
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩, ⟨116, 0⟩, ⟨28, 0⟩], ⟨158224, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 116⟩, ⟨0, 28⟩], ⟨0, 158224⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 29⟩, ⟨0, 7⟩], ⟨0, 25052⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩], ⟨0, 86464⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩, ⟨28, 0⟩], ⟨28448, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨36656, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 13744⟩⟩, [7], [8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 6, 6], [7, 7], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨0, by decide⟩],
    95361242991177196069583310667861540117504608539873489760109277189555103958781740923748352⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk071_checked :
    geometryD6Chunk071.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk072Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13162, 13578, 13786, 14400, 17078, 21596], 26⟩, [⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 3, 4, 8, 5], ![0, 1, 3, 6, 9, 8], ![0, 1, 3, 6, 8, 5], ![0, 10, 3, 4, 8, 5], ![0, 10, 3, 6, 9, 8], ![0, 10, 3, 6, 8, 5], ![0, 10, 11, 4, 8, 5], ![0, 10, 11, 12, 8, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 14, 15, 9, 8], ![0, 10, 14, 15, 12, 8], ![0, 10, 14, 6, 9, 8], ![0, 10, 14, 6, 8, 5], ![0, 10, 14, 12, 8, 5], ![0, 10, 14, 12, 13, 5], ![0, 16, 17, 1, 9, 8], ![0, 16, 17, 15, 9, 8], ![0, 16, 17, 15, 12, 8], ![0, 16, 1, 7, 6, 5], ![0, 16, 1, 6, 9, 8], ![0, 16, 1, 6, 8, 5], ![0, 16, 14, 15, 9, 8], ![0, 16, 14, 15, 12, 8], ![0, 16, 14, 6, 9, 8], ![0, 16, 14, 6, 8, 5], ![0, 16, 14, 12, 8, 5], ![0, 16, 14, 12, 13, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨172, 0⟩, ⟨0, 92⟩, ⟨0, 23⟩], ⟨24456, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨172, 0⟩, ⟨172, 0⟩, ⟨0, 23⟩], ⟨173880, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 6504⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 111⟩, ⟨0, 27⟩, ⟨0, 23⟩, ⟨0, 92⟩, ⟨0, 23⟩], ⟨0, 149592⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 84⟩, ⟨0, 88⟩, ⟨92, 0⟩, ⟨23, 0⟩], ⟨0, 24456⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 107824⟩⟩, [6, 9, 10, 11], [7, 8, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨0, 42⟩, ⟨172, 0⟩, ⟨172, 0⟩, ⟨0, 23⟩], ⟨173880, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 107824⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨22, 0⟩, ⟨0, 0⟩], ⟨12452, 0⟩⟩, [7, 12, 13, 14, 24, 25, 26], [8, 15, 16, 17, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 121⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 200⟩, ⟨0, 28⟩], ⟨0, 289936⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 121⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 0⟩, ⟨0, 28⟩], ⟨0, 176736⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 25⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 12144⟩⟩, [12, 19, 24], [13, 20, 25]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨3368, 0⟩⟩, [12, 13, 18, 19, 20, 24, 25], [14, 15, 21, 22, 23, 26, 27]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 93⟩, ⟨93, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨0, 25000⟩⟩, [14, 15, 26, 27], [16, 17, 28, 29]⟩,
      ⟨⟨![⟨0, 259⟩, ⟨0, 651⟩, ⟨651, 0⟩, ⟨2046, 0⟩, ⟨0, 259⟩], ⟨872100, 0⟩⟩, [16, 28], [17, 29]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 18⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 12144⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨14, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨24904, 0⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨93, 0⟩, ⟨0, 148⟩, ⟨0, 37⟩], ⟨0, 124616⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨93, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨0, 25000⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨9, 0⟩, ⟨0, 37⟩, ⟨148, 0⟩, ⟨37, 0⟩], ⟨124616, 0⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 8, 8, 8, 4, 4, 4, 4, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 8, 8, 8, 4, 4, 4, 4, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 4, 4, 4, 4, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 11, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 14, 14, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 14, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 15, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [15, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [17, 17, 14, 14, 14, 18, 18, 18, 18, 18, 18], [13, 14, 14, 14, 18, 18, 18, 18, 18, 18], [14, 14, 14, 18, 18, 18, 18, 18, 18], [19, 19, 20, 20, 20, 20, 20, 20], [21, 20, 20, 20, 20, 20, 20], [20, 20, 20, 20, 20, 20], [13, 14, 14, 10, 10], [14, 14, 10, 10], [10, 15, 15], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨1, by decide⟩],
    95361242991177196069583310667861540117504608540047714331323760575531498304220494206861312⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk073 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6553, 6942, 6995, 7172, 9516, 9622], 13⟩, [⟨![464, 552, 552, 552, 740, 740], 1⟩, ⟨![492, 538, 538, 566, 733, 733], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 7⟩], ⟨0, 25052⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 24904⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 21⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 24904⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 35880⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨6, by decide⟩],
    95361242991177196069576570681194752457553018738225582649545749590598682390796557157924864⟩,
  ⟨⟨⟨![8710, 9011, 9087, 9450, 12288, 12654], 17⟩, [⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 9, 2, 4], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 3, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 3, 4, 5, 11]], [
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 0⟩], ⟨0, 12452⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨0, 38152⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨9, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 74⟩, ⟨0, 9⟩], ⟨0, 87960⟩⟩, [1, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨79, 0⟩, ⟨0, 9⟩], ⟨33608, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 74⟩, ⟨0, 9⟩], ⟨0, 66008⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨74, 0⟩, ⟨9, 0⟩], ⟨66008, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 6], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨16, by decide⟩],
    95361242991177196069576570681194752457555941741500244455382156921578488729167735432413184⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk073_checked :
    geometryD6Chunk073.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk074 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9883, 10004, 10103, 10596, 13814, 14000], 19⟩, [⟨![538, 538, 538, 566, 710, 710], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![515, 515, 538, 566, 733, 733], 1⟩, ⟨![1568, 1568, 1568, 1698, 2199, 2199], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 5, 6], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 1, 8, 9, 3, 6], ![0, 10, 11, 9, 3, 6], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 5, 6], ![0, 10, 1, 9, 3, 6]], [
      ⟨⟨![⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 49808⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 0⟩], ⟨0, 12452⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨30424, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨9, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩], ⟨71760, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨7, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨23, 0⟩], ⟨5520, 0⟩⟩, [3, 4, 7, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 7⟩, ⟨21, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 30424⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨46, 0⟩], ⟨11040, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 6, 6], [7, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨26, by decide⟩],
    95361242991177196069576570681194752457555941027876398102402374848760532533095354328940544⟩,
  ⟨⟨⟨![7228, 7362, 7496, 7738, 10033, 10543], 14⟩, [⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 8, 4], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 29⟩, ⟨0, 7⟩], ⟨0, 25052⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩], ⟨0, 50400⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 21⟩, ⟨0, 58⟩, ⟨0, 14⟩], ⟨0, 61080⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩], ⟨0, 50400⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨31, by decide⟩],
    95361242991177196069576570681194752457555941786101734852440867903449468815661465037963264⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk074_checked :
    geometryD6Chunk074.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk075Packet : ChamberPacket 5 :=
  ⟨⟨⟨![14024, 14306, 14454, 14882, 17329, 22205], 27⟩, [⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 552, 566, 826], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 5, 10], ![0, 1, 11, 6, 4, 5], ![0, 1, 11, 6, 7, 5], ![0, 1, 11, 9, 4, 5], ![0, 1, 11, 9, 5, 10], ![0, 1, 11, 7, 5, 10], ![0, 1, 11, 7, 12, 10], ![0, 13, 8, 3, 4, 5], ![0, 13, 8, 9, 4, 5], ![0, 13, 8, 9, 5, 10], ![0, 13, 14, 3, 4, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 4, 5], ![0, 15, 2, 6, 7, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 11, 6, 4, 5], ![0, 15, 11, 6, 7, 5], ![0, 15, 11, 9, 4, 5], ![0, 15, 11, 9, 5, 10], ![0, 15, 11, 7, 5, 10], ![0, 15, 11, 7, 12, 10], ![0, 15, 13, 9, 4, 5], ![0, 15, 13, 9, 5, 10], ![0, 15, 13, 14, 4, 5], ![0, 15, 16, 11, 9, 10], ![0, 15, 16, 11, 12, 10], ![0, 15, 16, 13, 9, 10], ![0, 15, 16, 17, 11, 12], ![0, 15, 16, 17, 18, 12]], [
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨107, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 25392⟩⟩, [0, 16], [1, 2, 17, 18]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨1104, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0, 1, 2, 3, 12], [4, 5, 6, 7, 8, 9, 10, 11, 13, 14]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨79, 0⟩, ⟨102, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨165272, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨34970, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨47344, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 107⟩, ⟨107, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 25392⟩⟩, [1, 6, 17, 20], [2, 7, 18, 21]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨0, 36⟩, ⟨7, 0⟩, ⟨43, 0⟩, ⟨0, 22⟩], ⟨0, 24288⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [4, 6, 7, 8, 13], [5, 9, 10, 11, 14]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 50⟩, ⟨7, 0⟩, ⟨43, 0⟩, ⟨0, 22⟩], ⟨0, 24288⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 308⟩, ⟨0, 700⟩, ⟨1275, 0⟩, ⟨0, 575⟩, ⟨0, 308⟩], ⟨0, 340032⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨553, 0⟩, ⟨553, 0⟩, ⟨98, 0⟩, ⟨3021, 0⟩, ⟨0, 455⟩], ⟨2015520, 0⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨65, 0⟩, ⟨0, 14⟩], ⟨19514, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨0, 14⟩], ⟨62016, 0⟩⟩, [12, 13, 14, 15], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨130302, 0⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨538, 0⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨157, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨167424, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨44, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨23672, 0⟩⟩, [20, 21, 22], [23, 24, 25]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨117928, 0⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨23672, 0⟩⟩, [20, 21, 22, 23, 24, 25], [29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 554⟩, ⟨0, 876⟩, ⟨0, 715⟩, ⟨0, 0⟩, ⟨0, 253⟩], ⟨0, 1297208⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 175⟩, ⟨1100, 0⟩, ⟨0, 0⟩, ⟨0, 154⟩], ⟨421784, 0⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 910⟩, ⟨2405, 0⟩, ⟨0, 0⟩, ⟨0, 161⟩], ⟨713184, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨455, 0⟩, ⟨455, 0⟩, ⟨0, 2405⟩, ⟨0, 0⟩, ⟨161, 0⟩], ⟨0, 713184⟩⟩, [26, 27], [28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨31008, 0⟩⟩, [26, 27, 28], [29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 93⟩, ⟨130, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 24904⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨0, 130⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨24904, 0⟩⟩, [29, 30], [31]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 24904⟩⟩, [29, 30], [32, 33]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 72⟩], ⟨0, 40752⟩⟩, [31], [32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 12452⟩⟩, [32], [33]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 11, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [8, 11, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 0, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [6, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [6, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19], [16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19], [17, 20, 20, 18, 18, 18, 19, 19, 19, 19, 19], [20, 20, 18, 18, 18, 19, 19, 19, 19, 19], [21, 18, 18, 18, 19, 19, 19, 19, 19], [18, 18, 18, 19, 19, 19, 19, 19], [22, 23, 24, 24, 24, 24, 24], [23, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24], [25, 26, 27, 27], [26, 27, 27], [28, 28], [29], []],
    [VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk032 massD6Chunk032_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk032 massD6Chunk032_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk032 massD6Chunk032_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk032 massD6Chunk032_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk032 massD6Chunk032_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk032 massD6Chunk032_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk032 massD6Chunk032_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk032 massD6Chunk032_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk032 massD6Chunk032_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk032 massD6Chunk032_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk032 massD6Chunk032_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk032 massD6Chunk032_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk033 massD6Chunk033_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨7, by decide⟩],
    95361242991177196069576570681194752457555941786275959423655351289425863161100218321076224⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk076 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4684, 5080, 5168, 5212, 7840, 8016], 10⟩, [⟨![1392, 1568, 1568, 1568, 2352, 2352], 3⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 464, 464, 464, 872, 872], 1⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨8, by decide⟩],
    95361242991177196069583310771132810186941819086171484884665637233571275410437857584611328⟩,
  ⟨⟨⟨![6614, 6908, 7070, 7606, 10767, 11435], 14⟩, [⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 464, 464, 464, 872, 872], 1⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![464, 464, 464, 566, 770, 872], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 501, 501, 566, 770, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 8, 2, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨65, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨65, 0⟩, ⟨28, 0⟩], ⟨50400, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨58, 0⟩, ⟨14, 0⟩], ⟨77016, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨58, 0⟩, ⟨14, 0⟩], ⟨50104, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩], ⟨25052, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨13, by decide⟩],
    95361242991177196069583310771132810186944742089446146690502044564551081748809035859099648⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk076_checked :
    geometryD6Chunk076.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk077 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7616, 7734, 7970, 8868, 12511, 12901], 16⟩, [⟨![464, 464, 464, 566, 821, 821], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 464, 464, 464, 872, 872], 1⟩, ⟨![464, 464, 464, 566, 770, 872], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![464, 501, 501, 566, 770, 798], 1⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 464, 538, 566, 784, 784], 1⟩, ⟨![1466, 1466, 1466, 1698, 2352, 2352], 3⟩, ⟨![464, 501, 501, 566, 784, 784], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 3, 4, 8, 5], ![0, 9, 1, 6, 4, 5], ![0, 9, 1, 6, 7, 5], ![0, 9, 1, 4, 8, 5], ![0, 9, 10, 6, 4, 5], ![0, 9, 10, 6, 7, 5], ![0, 9, 10, 11, 7, 5]], [
      ⟨⟨![⟨125, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩], ⟨187024, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨24904, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨125, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨125, 0⟩, ⟨74, 0⟩], ⟨236832, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩], ⟨133200, 0⟩⟩, [1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨0, 125⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 187024⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨125, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨125, 0⟩, ⟨74, 0⟩], ⟨236832, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨125, 0⟩, ⟨74, 0⟩], ⟨183008, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [3, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨9, by decide⟩],
    95361242991177196069583310771132810186944741375822300337522262491733125552736654755627008⟩,
  ⟨⟨⟨![6614, 6827, 7151, 7606, 10605, 11597], 14⟩, [⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 464, 464, 566, 770, 872], 1⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 464, 464, 464, 872, 872], 1⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 3, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 51⟩, ⟨0, 7⟩], ⟨0, 37504⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 51⟩, ⟨0, 14⟩], ⟨0, 25200⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨0, 51⟩, ⟨0, 14⟩], ⟨28624, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨0, 51⟩, ⟨0, 14⟩], ⟨0, 25200⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨0, by decide⟩],
    95361242991177196069583310771132810186944742134047637087560755546422061835302765464649728⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk077_checked :
    geometryD6Chunk077.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk078 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11372, 11798, 12122, 12976, 16981, 21151], 24⟩, [⟨![464, 464, 464, 566, 714, 928], 1⟩, ⟨![464, 464, 464, 464, 872, 872], 1⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![464, 464, 464, 566, 770, 872], 1⟩, ⟨![464, 464, 464, 464, 816, 928], 1⟩, ⟨![1392, 1568, 1568, 1568, 1920, 2784], 3⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![508, 508, 508, 508, 640, 928], 1⟩, ⟨![464, 501, 501, 566, 640, 928], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![1466, 1466, 1466, 1698, 1920, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 8, 3, 6, 7], ![0, 9, 1, 2, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 2, 5], ![0, 9, 10, 11, 12, 2], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 3, 6, 7], ![0, 13, 14, 2, 6, 5], ![0, 13, 14, 2, 6, 7], ![0, 13, 14, 11, 2, 5], ![0, 13, 14, 11, 12, 2], ![0, 13, 14, 15, 2, 7], ![0, 13, 14, 15, 12, 2], ![0, 13, 10, 2, 4, 5], ![0, 13, 10, 11, 2, 5], ![0, 13, 10, 11, 12, 2]], [
      ⟨⟨![⟨1820, 0⟩, ⟨0, 1820⟩, ⟨851, 0⟩, ⟨2923, 0⟩, ⟨1887, 0⟩], ⟨3396600, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1820, 0⟩, ⟨0, 1428⟩, ⟨459, 0⟩, ⟨2923, 0⟩, ⟨1887, 0⟩], ⟨3396600, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1428⟩, ⟨0, 1428⟩, ⟨459, 0⟩, ⟨2923, 0⟩, ⟨1887, 0⟩], ⟨1889528, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 79⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 37⟩], ⟨0, 9704⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 8⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 25376⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨14, 0⟩, ⟨88, 0⟩, ⟨0, 0⟩], ⟨103632, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 18⟩, ⟨0, 4⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 12688⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 12688⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨51816, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩, ⟨0, 0⟩], ⟨25908, 0⟩⟩, [8, 9, 11, 13, 14], [10, 12, 15, 16]⟩,
      ⟨⟨![⟨121, 0⟩, ⟨0, 65⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 37⟩], ⟨0, 9704⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 79⟩, ⟨0, 51⟩, ⟨0, 237⟩, ⟨0, 65⟩], ⟨0, 277528⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 5864⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨121, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 37⟩], ⟨0, 9704⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 58⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 44⟩, ⟨0, 0⟩], ⟨0, 51816⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨0, 29⟩, ⟨0, 29⟩, ⟨0, 101⟩, ⟨0, 29⟩], ⟨0, 118240⟩⟩, [15], [16]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [11, 11, 11, 11, 11, 11, 12, 12, 12], [10, 13, 13, 14, 14, 15, 15, 15], [13, 13, 14, 14, 15, 15, 15], [8, 10, 10, 15, 15, 15], [10, 10, 15, 15, 15], [16, 15, 15, 15], [15, 15, 15], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨0, by decide⟩],
    95361242991177196069583310771132810186944742134221861658775238932398456180741518747762688⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk078_checked :
    geometryD6Chunk078.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk079 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5672, 6200, 6624, 6736, 8880, 9088], 12⟩, [⟨![464, 538, 538, 566, 747, 747], 1⟩, ⟨![464, 538, 566, 566, 733, 733], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 464, 566, 566, 770, 770], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![464, 552, 552, 552, 740, 740], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 1, 8, 2, 6, 5], ![0, 2, 3, 4, 5, 9], ![0, 2, 3, 6, 5, 9], ![0, 2, 3, 6, 10, 9], ![0, 2, 7, 3, 4, 9], ![0, 2, 7, 3, 10, 9], ![0, 2, 7, 10, 9, 11]], [
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 6200⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨0, 296⟩⟩, [0, 1, 4, 5, 6], [2, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨7, 0⟩, ⟨0, 30⟩, ⟨14, 0⟩], ⟨4776, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 50400⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 62800⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 63392⟩⟩, [5, 7], [6, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨0, 41440⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [4, 4, 1, 1, 1], [5, 1, 1, 1], [1, 1, 1], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨10, by decide⟩],
    95361242991177196069583310757850070596005140922347214728319264617947685185752132308959232⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk079_checked :
    geometryD6Chunk079.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk080 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5709, 6075, 6582, 6750, 8859, 9225], 12⟩, [⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 464, 566, 566, 770, 770], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 6, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 2, 7, 5], ![0, 9, 10, 4, 5, 11]], [
      ⟨⟨![⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 28408⟩⟩, [0, 4, 7], [1, 5, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨0, 23⟩], ⟨21400, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨0, 23⟩], ⟨0, 19448⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩], ⟨41400, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨62800, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩, ⟨23, 0⟩], ⟨91208, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩], ⟨50360, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [0, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨20, by decide⟩],
    95361242991177196069583310757850070596008063925621876534155671948927491524123310583447552⟩,
  ⟨⟨⟨![4818, 4874, 5464, 5632, 7578, 7634], 10⟩, [⟨![464, 464, 538, 566, 784, 784], 1⟩, ⟨![501, 501, 538, 566, 747, 747], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![464, 464, 566, 566, 770, 770], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 44⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 44⟩, ⟨0, 37⟩], ⟨0, 77576⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 146192⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨125, 0⟩, ⟨74, 0⟩], ⟨196000, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12992⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨25, by decide⟩],
    95361242991177196069583310757850070596008063211998030181175889876109535328050929479974912⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk080_checked :
    geometryD6Chunk080.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD4.Goldbach.DoubleSieve7Data150MassD4Part001

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D4Data004 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0001 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3279, 3288, 3297, 8136], 5⟩, [⟨![660, 660, 660, 1620], 1⟩, ⟨![657, 657, 657, 1629], 1⟩, ⟨![651, 660, 660, 1629], 1⟩, ⟨![1311, 1311, 1320, 3258], 2⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨0, by decide⟩],
    22835961041601095724070565998080611460669505536⟩,
  ⟨⟨⟨![4478, 4553, 4595, 11574], 7⟩, [⟨![657, 657, 657, 1629], 1⟩, ⟨![638, 638, 638, 1686], 1⟩, ⟨![594, 660, 660, 1686], 1⟩, ⟨![627, 627, 660, 1686], 1⟩, ⟨![651, 660, 660, 1629], 1⟩, ⟨![1311, 1311, 1320, 3258], 2⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨20, 0⟩], ⟨14454, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 8⟩, ⟨30, 0⟩], ⟨21681, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨3, by decide⟩],
    22835961041601095724070565961187123313250402304⟩,
  ⟨⟨⟨![4212, 4401, 4557, 12030], 7⟩, [⟨![638, 638, 638, 1686], 1⟩, ⟨![619, 619, 619, 1743], 1⟩, ⟨![537, 660, 660, 1743], 1⟩, ⟨![1197, 1197, 1320, 3486], 2⟩, ⟨![594, 660, 660, 1686], 1⟩, ⟨![627, 627, 660, 1686], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨79, 0⟩], ⟨78474, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨3, 0⟩, ⟨79, 0⟩], ⟨78474, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨6, by decide⟩],
    22835961041601095724070565942740379239540850688⟩,
  ⟨⟨⟨![4047, 4326, 4527, 12300], 7⟩, [⟨![619, 619, 619, 1743], 1⟩, ⟨![608, 608, 608, 1776], 1⟩, ⟨![504, 660, 660, 1776], 1⟩, ⟨![582, 582, 660, 1776], 1⟩, ⟨![537, 660, 660, 1743], 1⟩, ⟨![1197, 1197, 1320, 3486], 2⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨74, 0⟩], ⟨96564, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨15, 0⟩, ⟨37, 0⟩], ⟨48282, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨9, by decide⟩],
    22835961041601095724070565933517007202686074880⟩,
  ⟨⟨⟨![3344, 3680, 3848, 10728], 6⟩, [⟨![608, 608, 608, 1776], 1⟩, ⟨![600, 600, 600, 1800], 1⟩, ⟨![480, 660, 660, 1800], 1⟩, ⟨![570, 570, 660, 1800], 1⟩, ⟨![504, 660, 660, 1776], 1⟩, ⟨![582, 582, 660, 1776], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩], ⟨27360, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨11, 0⟩, ⟨19, 0⟩], ⟨27360, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨12, by decide⟩],
    22835961041601095724070565928905321184258686976⟩,
  ⟨⟨⟨![3256, 3640, 3832, 10872], 6⟩, [⟨![600, 600, 600, 1800], 1⟩, ⟨![456, 660, 660, 1824], 1⟩, ⟨![592, 592, 592, 1824], 1⟩, ⟨![558, 558, 660, 1824], 1⟩, ⟨![480, 660, 660, 1800], 1⟩, ⟨![570, 570, 660, 1800], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨7, 0⟩], ⟨10200, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨30600, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨15, by decide⟩],
    22835961041601095724070565926599478175548309504⟩,
  ⟨⟨⟨![2313, 3201, 3234, 9252], 5⟩, [⟨![912, 1287, 1287, 3714], 2⟩, ⟨![456, 627, 660, 1857], 1⟩, ⟨![456, 660, 660, 1824], 1⟩, ⟨![489, 627, 627, 1857], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨16, by decide⟩],
    22835961041601095724070565925446697958185631744⟩,
  ⟨⟨⟨![3600, 4113, 4554, 12933], 7⟩, [⟨![1083, 1083, 1320, 3714], 2⟩, ⟨![456, 627, 660, 1857], 1⟩, ⟨![456, 660, 660, 1824], 1⟩, ⟨![489, 627, 627, 1857], 1⟩, ⟨![558, 558, 660, 1824], 1⟩, ⟨![558, 558, 627, 1857], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨79, 0⟩, ⟨57, 0⟩, ⟨22, 0⟩], ⟨88164, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 11⟩, ⟨0, 46⟩], ⟨0, 30360⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨19, by decide⟩],
    22835961041601095724070565925446697408429817856⟩,
  ⟨⟨⟨![3234, 3576, 3747, 11043], 6⟩, [⟨![592, 592, 592, 1824], 1⟩, ⟨![581, 581, 581, 1857], 1⟩, ⟨![489, 627, 627, 1857], 1⟩, ⟨![558, 558, 627, 1857], 1⟩, ⟨![456, 660, 660, 1824], 1⟩, ⟨![558, 558, 660, 1824], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨35, 0⟩, ⟨35, 0⟩, ⟨68, 0⟩], ⟨81696, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 12⟩, ⟨0, 34⟩], ⟨0, 40848⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨22, by decide⟩],
    22835961041601095724070565925446556670941462528⟩,
  ⟨⟨⟨![3315, 4296, 4419, 13170], 7⟩, [⟨![912, 1287, 1287, 3714], 2⟩, ⟨![456, 615, 615, 1914], 1⟩, ⟨![456, 570, 660, 1914], 1⟩, ⟨![546, 570, 570, 1914], 1⟩, ⟨![456, 627, 660, 1857], 1⟩, ⟨![489, 627, 627, 1857], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨49, 0⟩, ⟨11, 0⟩, ⟨49, 0⟩], ⟨60954, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩], ⟨60954, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨25, by decide⟩],
    22835961041601095724070565924870237205882208256⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0001_checked : w150D4Packet0001.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0001_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0001) 1679616000000 15283431 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0002 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4659, 5106, 5694, 16941], 9⟩, [⟨![1083, 1083, 1320, 3714], 2⟩, ⟨![456, 627, 660, 1857], 1⟩, ⟨![489, 627, 627, 1857], 1⟩, ⟨![546, 570, 570, 1914], 1⟩, ⟨![456, 570, 660, 1914], 1⟩, ⟨![513, 513, 660, 1914], 1⟩, ⟨![558, 558, 570, 1914], 1⟩, ⟨![558, 558, 627, 1857], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 2, 3], ![0, 7, 6, 3]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 11⟩], ⟨0, 39750⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2826⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨57, 0⟩, ⟨22, 0⟩], ⟨88164, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩], ⟨2640, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨11, 0⟩], ⟨39750, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 27⟩, ⟨0, 8⟩], ⟨0, 13944⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨31, by decide⟩],
    22835961041601095724070565924870236656126394368⟩,
  ⟨⟨⟨![3294, 3456, 3537, 11313], 6⟩, [⟨![581, 581, 581, 1857], 1⟩, ⟨![562, 562, 562, 1914], 1⟩, ⟨![546, 570, 570, 1914], 1⟩, ⟨![558, 558, 570, 1914], 1⟩, ⟨![489, 627, 627, 1857], 1⟩, ⟨![558, 558, 627, 1857], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨46, 0⟩], ⟨13944, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨15, 0⟩, ⟨0, 23⟩], ⟨0, 6972⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨34, by decide⟩],
    22835961041601095724070565924870095918638039040⟩,
  ⟨⟨⟨![4410, 5070, 5397, 17523], 9⟩, [⟨![456, 615, 615, 1914], 1⟩, ⟨![558, 558, 558, 1926], 1⟩, ⟨![513, 513, 603, 1971], 1⟩, ⟨![513, 558, 558, 1971], 1⟩, ⟨![912, 1173, 1173, 3942], 2⟩, ⟨![456, 513, 660, 1971], 1⟩, ⟨![456, 570, 660, 1914], 1⟩, ⟨![546, 570, 570, 1914], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2], ![0, 6, 1, 2], ![0, 6, 7, 1], ![0, 6, 5, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2142⟩⟩, [0, 3], [1, 2, 5]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨15, 0⟩, ⟨53, 0⟩], ⟨59148, 0⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 19⟩, ⟨19, 0⟩], ⟨0, 13680⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨15, 0⟩, ⟨34, 0⟩], ⟨45639, 0⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨29574, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 68⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 91278⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 3, 3, 3], [3, 3, 3], [4, 0], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨40, by decide⟩],
    22835961041601095724070565924582006829730496512⟩,
  ⟨⟨⟨![2127, 2172, 2262, 7839], 4⟩, [⟨![543, 543, 543, 1971], 1⟩, ⟨![558, 558, 558, 1926], 1⟩, ⟨![513, 513, 603, 1971], 1⟩, ⟨![513, 558, 558, 1971], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨41, by decide⟩],
    22835961041601095724070565924582006864090234880⟩,
  ⟨⟨⟨![4569, 4764, 5601, 17466], 9⟩, [⟨![513, 513, 660, 1914], 1⟩, ⟨![456, 570, 660, 1914], 1⟩, ⟨![546, 570, 570, 1914], 1⟩, ⟨![558, 558, 558, 1926], 1⟩, ⟨![456, 513, 660, 1971], 1⟩, ⟨![513, 513, 603, 1971], 1⟩, ⟨![969, 969, 1320, 3942], 2⟩, ⟨![558, 558, 570, 1914], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 3, 5], ![0, 6, 4, 5], ![0, 7, 2, 3]], [
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 30⟩], ⟨0, 70074⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 27342⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 513⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨19, 0⟩, ⟨30, 0⟩], ⟨54684, 0⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1026, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨30, 0⟩], ⟨70074, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 3], [4, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨46, by decide⟩],
    22835961041601095724070565924582006279974682624⟩,
  ⟨⟨⟨![2224, 2248, 2260, 7668], 4⟩, [⟨![562, 562, 562, 1914], 1⟩, ⟨![546, 570, 570, 1914], 1⟩, ⟨![558, 558, 570, 1914], 1⟩, ⟨![558, 558, 558, 1926], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨47, by decide⟩],
    22835961041601095724070565924581865542486327296⟩,
  ⟨⟨⟨![3306, 3771, 4212, 13911], 7⟩, [⟨![912, 1173, 1173, 3942], 2⟩, ⟨![456, 513, 660, 1971], 1⟩, ⟨![456, 456, 660, 2028], 1⟩, ⟨![513, 513, 603, 1971], 1⟩, ⟨![456, 558, 558, 2028], 1⟩, ⟨![513, 558, 558, 1971], 1⟩], [![0, 1, 2, 3], ![0, 4, 3, 5], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 38⟩, ⟨0, 49⟩, ⟨0, 87⟩], ⟨0, 97092⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 19⟩, ⟨19, 0⟩], ⟨0, 13680⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨50, by decide⟩],
    22835961041601095724070565924437891641654640640⟩,
  ⟨⟨⟨![3005, 3152, 3446, 11997], 6⟩, [⟨![543, 543, 543, 1971], 1⟩, ⟨![456, 558, 558, 2028], 1⟩, ⟨![513, 513, 603, 1971], 1⟩, ⟨![513, 558, 558, 1971], 1⟩, ⟨![456, 456, 660, 2028], 1⟩, ⟨![524, 524, 524, 2028], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 53⟩, ⟨0, 34⟩], ⟨0, 55386⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 29⟩, ⟨0, 29⟩], ⟨0, 36924⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨53, by decide⟩],
    22835961041601095724070565924437891676014379008⟩,
  ⟨⟨⟨![2394, 2451, 3243, 9912], 5⟩, [⟨![969, 969, 1320, 3942], 2⟩, ⟨![456, 513, 660, 1971], 1⟩, ⟨![456, 456, 660, 2028], 1⟩, ⟨![513, 513, 603, 1971], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨54, by decide⟩],
    22835961041601095724070565924437891091898826752⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0002_checked : w150D4Packet0002.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0002_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0002) 1679616000000 27164889 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0003 : List (ChamberPacket 3) := [
  ⟨⟨⟨![1892, 1994, 2198, 8316], 4⟩, [⟨![456, 456, 456, 2232], 1⟩, ⟨![456, 456, 660, 2028], 1⟩, ⟨![456, 558, 558, 2028], 1⟩, ⟨![524, 524, 524, 2028], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨55, by decide⟩],
    22835961041601095724070565924365834083033415680⟩,
  ⟨⟨⟨![5220, 5250, 5328, 13002], 8⟩, [⟨![660, 660, 660, 1620], 1⟩, ⟨![660, 660, 672, 1608], 1⟩, ⟨![1299, 1299, 1344, 3258], 2⟩, ⟨![639, 660, 672, 1629], 1⟩, ⟨![651, 660, 660, 1629], 1⟩, ⟨![1311, 1311, 1320, 3258], 2⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 7⟩], ⟨0, 9900⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 7⟩], ⟨0, 9900⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨58, by decide⟩],
    22835961041601085582865764172245399487043862528⟩,
  ⟨⟨⟨![6324, 6498, 6660, 16518], 10⟩, [⟨![651, 660, 660, 1629], 1⟩, ⟨![594, 660, 660, 1686], 1⟩, ⟨![627, 627, 660, 1686], 1⟩, ⟨![621, 621, 672, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩, ⟨![1299, 1299, 1344, 3258], 2⟩, ⟨![639, 660, 672, 1629], 1⟩, ⟨![1311, 1311, 1320, 3258], 2⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩], ⟨11220, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨20424, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨0, 16⟩, ⟨3, 0⟩], ⟨5742, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨180, 0⟩, ⟨161, 0⟩], ⟨243288, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 2016⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨64, by decide⟩],
    22835961041601085582865764135351911339624759296⟩,
  ⟨⟨⟨![5868, 6270, 6660, 17202], 10⟩, [⟨![594, 660, 660, 1686], 1⟩, ⟨![537, 660, 660, 1743], 1⟩, ⟨![1197, 1197, 1320, 3486], 2⟩, ⟨![1185, 1185, 1344, 3486], 2⟩, ⟨![525, 660, 672, 1743], 1⟩, ⟨![621, 621, 672, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩, ⟨![627, 627, 660, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨45, 0⟩], ⟨34980, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨20196, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨3, 0⟩, ⟨22, 0⟩], ⟨40854, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨128, 0⟩, ⟨299, 0⟩], ⟨312708, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 7392⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨70, by decide⟩],
    22835961041601085582865764116905167265915207680⟩,
  ⟨⟨⟨![5598, 6180, 6660, 17562], 10⟩, [⟨![537, 660, 660, 1743], 1⟩, ⟨![504, 660, 660, 1776], 1⟩, ⟨![582, 582, 660, 1776], 1⟩, ⟨![576, 576, 672, 1776], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![1185, 1185, 1344, 3486], 2⟩, ⟨![525, 660, 672, 1743], 1⟩, ⟨![1197, 1197, 1320, 3486], 2⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨5280, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨15, 0⟩], ⟨14688, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨30, 0⟩, ⟨41, 0⟩], ⟨74784, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨180, 0⟩, ⟨268, 0⟩, ⟨675, 0⟩], ⟨719040, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 41⟩], ⟨0, 27552⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨76, by decide⟩],
    22835961041601085582865764107681795229060431872⟩,
  ⟨⟨⟨![4236, 4932, 5328, 14304], 8⟩, [⟨![504, 660, 660, 1776], 1⟩, ⟨![480, 660, 660, 1800], 1⟩, ⟨![570, 570, 660, 1800], 1⟩, ⟨![564, 564, 672, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![576, 576, 672, 1776], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![582, 582, 660, 1776], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩], ⟨5940, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩], ⟨23400, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨9, 0⟩, ⟨21, 0⟩], ⟨23328, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 8736⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨82, by decide⟩],
    22835961041601085582865764103070109210633043968⟩,
  ⟨⟨⟨![3036, 3636, 4008, 10920], 6⟩, [⟨![456, 648, 672, 1824], 1⟩, ⟨![552, 552, 672, 1824], 1⟩, ⟨![558, 558, 660, 1824], 1⟩, ⟨![558, 558, 672, 1812], 1⟩, ⟨![456, 660, 672, 1812], 1⟩, ⟨![456, 660, 660, 1824], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨17856, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 12336⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨85, by decide⟩],
    22835961041601085582865764100764406939411021824⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0003_checked : w150D4Packet0003.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0003_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0003) 1679616000000 12486528 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0004 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4110, 4890, 5328, 14472], 8⟩, [⟨![480, 660, 660, 1800], 1⟩, ⟨![456, 660, 672, 1812], 1⟩, ⟨![456, 660, 660, 1824], 1⟩, ⟨![558, 558, 660, 1824], 1⟩, ⟨![558, 558, 672, 1812], 1⟩, ⟨![564, 564, 672, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![570, 570, 660, 1800], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 5, 6, 1], ![0, 7, 3, 4], ![0, 7, 5, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨34, 0⟩], ⟨39180, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2460, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨16740, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨16, 0⟩], ⟨20340, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩], ⟨0, 10080⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨91, by decide⟩],
    22835961041601085582865764100764266201922666496⟩,
  ⟨⟨⟨![5088, 5814, 6660, 18438], 10⟩, [⟨![456, 660, 660, 1824], 1⟩, ⟨![456, 627, 660, 1857], 1⟩, ⟨![1083, 1083, 1320, 3714], 2⟩, ⟨![1071, 1071, 1344, 3714], 2⟩, ⟨![456, 615, 672, 1857], 1⟩, ⟨![558, 558, 660, 1824], 1⟩, ⟨![552, 552, 672, 1824], 1⟩, ⟨![456, 648, 672, 1824], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨53, 0⟩], ⟨31332, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨57, 0⟩, ⟨68, 0⟩], ⟨118524, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨15, 0⟩], ⟨14364, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨17, 0⟩], ⟨11424, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 75⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 104160⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨94, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨96, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨97, by decide⟩],
    22835961041601085582865764099611485434804174848⟩,
  ⟨⟨⟨![4998, 5544, 6660, 18798], 10⟩, [⟨![456, 627, 660, 1857], 1⟩, ⟨![456, 570, 660, 1914], 1⟩, ⟨![513, 513, 660, 1914], 1⟩, ⟨![507, 507, 672, 1914], 1⟩, ⟨![456, 558, 672, 1914], 1⟩, ⟨![1083, 1083, 1320, 3714], 2⟩, ⟨![1071, 1071, 1344, 3714], 2⟩, ⟨![456, 615, 672, 1857], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨9396, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5058, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨19512, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 19512⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨57, 0⟩], ⟨38304, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 38295⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨102, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨103, by decide⟩],
    22835961041601085582865764099035024682500751360⟩,
  ⟨⟨⟨![4770, 5088, 6660, 19482], 10⟩, [⟨![456, 570, 660, 1914], 1⟩, ⟨![456, 513, 660, 1971], 1⟩, ⟨![969, 969, 1320, 3942], 2⟩, ⟨![957, 957, 1344, 3942], 2⟩, ⟨![456, 501, 672, 1971], 1⟩, ⟨![513, 513, 660, 1914], 1⟩, ⟨![507, 507, 672, 1914], 1⟩, ⟨![456, 558, 672, 1914], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨6252, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3258, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨19284, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 19284⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨12768, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 42618⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨106, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨109, by decide⟩],
    22835961041601085582865764098746794306349039616⟩,
  ⟨⟨⟨![3750, 3852, 5328, 15870], 8⟩, [⟨![456, 456, 660, 2028], 1⟩, ⟨![456, 456, 672, 2016], 1⟩, ⟨![456, 501, 672, 1971], 1⟩, ⟨![957, 957, 1344, 3942], 2⟩, ⟨![456, 513, 660, 1971], 1⟩, ⟨![969, 969, 1320, 3942], 2⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨0, 6252⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨6252, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨111, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨112, by decide⟩],
    22835961041601085582865764098602679118273183744⟩,
  ⟨⟨⟨![5188, 5234, 5392, 12986], 8⟩, [⟨![660, 660, 672, 1608], 1⟩, ⟨![660, 660, 676, 1604], 1⟩, ⟨![1295, 1295, 1352, 3258], 2⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![1299, 1299, 1344, 3258], 2⟩, ⟨![639, 660, 672, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 25⟩], ⟨0, 22080⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨25, 0⟩], ⟨16800, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨115, by decide⟩],
    22835961041601080512263363259327793500231041024⟩,
  ⟨⟨⟨![6268, 6474, 6740, 16518], 10⟩, [⟨![1299, 1299, 1344, 3258], 2⟩, ⟨![621, 621, 672, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![619, 619, 676, 1686], 1⟩, ⟨![639, 660, 672, 1629], 1⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![1295, 1295, 1352, 3258], 2⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨41, 0⟩], ⟨27552, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨45, 0⟩, ⟨7, 0⟩], ⟨38478, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨46188, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 61⟩], ⟨0, 46188⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨21, 0⟩], ⟨8916, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 139⟩, ⟨0, 82⟩], ⟨0, 161622⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨117, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨118, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨119, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨120, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨121, by decide⟩],
    22835961041601080512263363222434305352811937792⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0004_checked : w150D4Packet0004.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0004_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0004) 1679616000000 5222640 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0005 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5812, 6246, 6740, 17202], 10⟩, [⟨![621, 621, 672, 1686], 1⟩, ⟨![1185, 1185, 1344, 3486], 2⟩, ⟨![525, 660, 672, 1743], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![1181, 1181, 1352, 3486], 2⟩, ⟨![582, 660, 672, 1686], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![619, 619, 676, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨139, 0⟩], ⟨93408, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨32, 0⟩, ⟨13, 0⟩], ⟨36681, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨45960, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 61⟩], ⟨0, 45960⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨39, 0⟩], ⟨23724, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 82⟩, ⟨0, 196⟩, ⟨0, 139⟩], ⟨0, 266046⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨122, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨123, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨124, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨125, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨126, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨127, by decide⟩],
    22835961041601080512263363203987561279102386176⟩,
  ⟨⟨⟨![5542, 6156, 6740, 17562], 10⟩, [⟨![1185, 1185, 1344, 3486], 2⟩, ⟨![576, 576, 672, 1776], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![574, 574, 676, 1776], 1⟩, ⟨![525, 660, 672, 1743], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![1181, 1181, 1352, 3486], 2⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨43, 0⟩], ⟨28896, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨67, 0⟩, ⟨45, 0⟩], ⟨96600, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨37, 0⟩], ⟨29604, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 37⟩], ⟨0, 29604⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨135, 0⟩], ⟨85980, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 139⟩, ⟨0, 205⟩, ⟨0, 172⟩], ⟨0, 319404⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨128, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨129, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨130, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨131, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨132, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨133, by decide⟩],
    22835961041601080512263363194764189242247610368⟩,
  ⟨⟨⟨![4188, 4916, 5392, 14304], 8⟩, [⟨![576, 576, 672, 1776], 1⟩, ⟨![564, 564, 672, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩, ⟨![562, 562, 676, 1800], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![574, 574, 676, 1776], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨49, 0⟩], ⟨32928, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨9, 0⟩, ⟨7, 0⟩], ⟨13920, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨5856, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 7⟩], ⟨0, 5856⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨21, 0⟩], ⟨13536, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 89376⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨134, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨135, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨136, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨137, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨138, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨139, by decide⟩],
    22835961041601080512263363190152503223820222464⟩,
  ⟨⟨⟨![4042, 4830, 5392, 14536], 8⟩, [⟨![456, 648, 672, 1824], 1⟩, ⟨![456, 660, 672, 1812], 1⟩, ⟨![558, 558, 672, 1812], 1⟩, ⟨![558, 558, 676, 1808], 1⟩, ⟨![456, 660, 676, 1808], 1⟩, ⟨![552, 552, 672, 1824], 1⟩, ⟨![550, 550, 676, 1824], 1⟩, ⟨![456, 644, 676, 1824], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨33360, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨912, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨0, 912⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨48, 0⟩], ⟨32448, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨86928, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨140, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨4, by decide⟩],
    22835961041601080512263363187846800952598200320⟩,
  ⟨⟨⟨![4086, 4882, 5392, 14440], 8⟩, [⟨![564, 564, 672, 1800], 1⟩, ⟨![456, 660, 672, 1812], 1⟩, ⟨![558, 558, 672, 1812], 1⟩, ⟨![558, 558, 676, 1808], 1⟩, ⟨![456, 660, 676, 1808], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩, ⟨![562, 562, 676, 1800], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 4, 3], ![0, 7, 6, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨51, 0⟩], ⟨53448, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨24, 0⟩], ⟨15564, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨10, by decide⟩],
    22835961041601080512263363187846660215109844992⟩,
  ⟨⟨⟨![5064, 5758, 6740, 18438], 10⟩, [⟨![456, 648, 672, 1824], 1⟩, ⟨![456, 615, 672, 1857], 1⟩, ⟨![1071, 1071, 1344, 3714], 2⟩, ⟨![1067, 1067, 1352, 3714], 2⟩, ⟨![456, 611, 676, 1857], 1⟩, ⟨![552, 552, 672, 1824], 1⟩, ⟨![550, 550, 676, 1824], 1⟩, ⟨![456, 644, 676, 1824], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨155, 0⟩], ⟨100512, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨75, 0⟩, ⟨53, 0⟩, ⟨64, 0⟩], ⟨111552, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨37, 0⟩], ⟨29280, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 37⟩], ⟨0, 29280⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨48, 0⟩], ⟨32448, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 221⟩, ⟨0, 155⟩, ⟨0, 155⟩], ⟨0, 305376⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨16, by decide⟩],
    22835961041601080512263363186693879447991353344⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0005_checked : w150D4Packet0005.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0005_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0005) 1679616000000 1878492 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0006 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4974, 5488, 6740, 18798], 10⟩, [⟨![456, 615, 672, 1857], 1⟩, ⟨![456, 558, 672, 1914], 1⟩, ⟨![507, 507, 672, 1914], 1⟩, ⟨![505, 505, 676, 1914], 1⟩, ⟨![456, 554, 676, 1914], 1⟩, ⟨![1071, 1071, 1344, 3714], 2⟩, ⟨![1067, 1067, 1352, 3714], 2⟩, ⟨![456, 611, 676, 1857], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨31104, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨34, 0⟩, ⟨53, 0⟩], ⟨89358, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨45276, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 61⟩], ⟨0, 45276⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨159, 0⟩], ⟨107484, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 106⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 111399⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨22, by decide⟩],
    22835961041601080512263363186117418695687929856⟩,
  ⟨⟨⟨![4746, 5032, 6740, 19482], 10⟩, [⟨![456, 558, 672, 1914], 1⟩, ⟨![456, 501, 672, 1971], 1⟩, ⟨![957, 957, 1344, 3942], 2⟩, ⟨![953, 953, 1352, 3942], 2⟩, ⟨![456, 497, 676, 1971], 1⟩, ⟨![507, 507, 672, 1914], 1⟩, ⟨![505, 505, 676, 1914], 1⟩, ⟨![456, 554, 676, 1914], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨41, 0⟩], ⟨23904, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨15, 0⟩, ⟨34, 0⟩], ⟨55386, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨45048, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 61⟩], ⟨0, 45048⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 155⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 121110⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨28, by decide⟩],
    22835961041601080512263363185829188319536218112⟩,
  ⟨⟨⟨![3734, 3820, 5392, 15854], 8⟩, [⟨![456, 456, 672, 2016], 1⟩, ⟨![456, 456, 676, 2012], 1⟩, ⟨![456, 497, 676, 1971], 1⟩, ⟨![953, 953, 1352, 3942], 2⟩, ⟨![456, 501, 672, 1971], 1⟩, ⟨![957, 957, 1344, 3942], 2⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 41⟩], ⟨0, 23904⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨41, 0⟩], ⟨23904, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨31, by decide⟩],
    22835961041601080512263363185685073131460362240⟩,
  ⟨⟨⟨![2523, 2601, 3066, 6210], 4⟩, [⟨![660, 660, 786, 1494], 1⟩, ⟨![660, 660, 708, 1572], 1⟩, ⟨![621, 621, 786, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨32, by decide⟩],
    22835961041601077976962162876655966801461510144⟩,
  ⟨⟨⟨![6163, 6401, 7342, 16094], 10⟩, [⟨![660, 660, 676, 1604], 1⟩, ⟨![1295, 1295, 1352, 3258], 2⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![1185, 1185, 1572, 3258], 2⟩, ⟨![621, 621, 786, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩, ⟨![660, 660, 708, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 5, 6]], [
      ⟨⟨![⟨22, 0⟩, ⟨0, 22⟩, ⟨27, 0⟩], ⟨18252, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨27, 0⟩], ⟨47292, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1996, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 286⟩, ⟨0, 704⟩, ⟨0, 351⟩], ⟨0, 890676⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩], ⟨98964, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨37, by decide⟩],
    22835961041601077976962162802868990506824630272⟩,
  ⟨⟨⟨![5869, 6303, 7310, 16518], 10⟩, [⟨![1295, 1295, 1352, 3258], 2⟩, ⟨![619, 619, 676, 1686], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩, ⟨![564, 564, 786, 1686], 1⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![1185, 1185, 1572, 3258], 2⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨96, 0⟩], ⟨64896, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨139, 0⟩, ⟨25, 0⟩], ⟨123090, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨167, 0⟩], ⟨255342, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 110⟩, ⟨0, 167⟩], ⟨0, 255342⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 44⟩, ⟨5, 0⟩], ⟨0, 25110⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 83⟩, ⟨0, 64⟩], ⟨0, 126144⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨43, by decide⟩],
    22835961041601077976962162765975502359405527040⟩,
  ⟨⟨⟨![3555, 4122, 5412, 12111], 7⟩, [⟨![456, 615, 786, 1743], 1⟩, ⟨![1071, 1071, 1572, 3486], 2⟩, ⟨![558, 558, 786, 1698], 1⟩, ⟨![558, 558, 741, 1743], 1⟩, ⟨![456, 660, 786, 1698], 1⟩, ⟨![456, 660, 741, 1743], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨19, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨29574, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨33564, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨46, by decide⟩],
    22835961041601077976962162747528899023184330752⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0006_checked : w150D4Packet0006.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0006_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0006) 1679616000000 23911497 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0007 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5959, 6780, 8006, 18855], 11⟩, [⟨![619, 619, 676, 1686], 1⟩, ⟨![456, 660, 786, 1698], 1⟩, ⟨![456, 660, 741, 1743], 1⟩, ⟨![558, 558, 741, 1743], 1⟩, ⟨![558, 558, 786, 1698], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![564, 564, 786, 1686], 1⟩, ⟨![1181, 1181, 1352, 3486], 2⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 5, 6, 1], ![0, 5, 7, 2], ![0, 8, 1, 4], ![0, 8, 6, 1], ![0, 9, 2, 3], ![0, 9, 7, 2]], [
      ⟨⟨![⟨3125, 0⟩, ⟨1295, 0⟩, ⟨4148, 0⟩], ⟨5540028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨163, 0⟩, ⟨0, 0⟩], ⟨126276, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩], ⟨109326, 0⟩⟩, [0, 1, 2], [3, 5, 6]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 122⟩], ⟨0, 162942⟩⟩, [0, 1, 2], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨41, 0⟩], ⟨0, 40374⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 98⟩, ⟨0, 41⟩], ⟨0, 113757⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 110⟩, ⟨0, 167⟩], ⟨0, 249072⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨32538, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨65, 0⟩, ⟨0, 204⟩], ⟨0, 137904⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [2, 3, 4, 4, 5, 5], [6, 4, 4, 5, 5], [4, 4, 5, 5], [7, 6, 6], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨55, by decide⟩],
    22835961041601077976962162747528758285695975424⟩,
  ⟨⟨⟨![4530, 5223, 6828, 15819], 9⟩, [⟨![456, 615, 786, 1743], 1⟩, ⟨![456, 660, 741, 1743], 1⟩, ⟨![558, 558, 741, 1743], 1⟩, ⟨![558, 558, 708, 1776], 1⟩, ⟨![456, 660, 708, 1776], 1⟩, ⟨![1071, 1071, 1572, 3486], 2⟩, ⟨![519, 519, 786, 1776], 1⟩, ⟨![456, 582, 786, 1776], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 45⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 68154⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 29574⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 15⟩], ⟨0, 39636⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨15, 0⟩], ⟨39636, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 42⟩, ⟨0, 53⟩], ⟨0, 96672⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 19290⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨61, by decide⟩],
    22835961041601077976962162738305526986329554944⟩,
  ⟨⟨⟨![4792, 5511, 6278, 15819], 9⟩, [⟨![1181, 1181, 1352, 3486], 2⟩, ⟨![456, 660, 741, 1743], 1⟩, ⟨![558, 558, 741, 1743], 1⟩, ⟨![558, 558, 708, 1776], 1⟩, ⟨![456, 660, 708, 1776], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![574, 574, 676, 1776], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 4, 3], ![0, 7, 6, 4]], [
      ⟨⟨![⟨0, 2891⟩, ⟨0, 1461⟩, ⟨0, 4420⟩], ⟨0, 5557776⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨139, 0⟩, ⟨269, 0⟩, ⟨0, 0⟩], ⟨240924, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 65⟩], ⟨0, 81732⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨65, 0⟩], ⟨81732, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 139⟩, ⟨0, 205⟩, ⟨0, 139⟩], ⟨0, 297096⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨67, by decide⟩],
    22835961041601077976962162738305386248841199616⟩,
  ⟨⟨⟨![3966, 4602, 5928, 14304], 8⟩, [⟨![456, 582, 786, 1776], 1⟩, ⟨![456, 660, 708, 1776], 1⟩, ⟨![558, 558, 708, 1776], 1⟩, ⟨![558, 558, 684, 1800], 1⟩, ⟨![456, 660, 684, 1800], 1⟩, ⟨![519, 519, 786, 1776], 1⟩, ⟨![507, 507, 786, 1800], 1⟩, ⟨![456, 558, 786, 1800], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32832⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11718⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 13⟩], ⟨0, 27864⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨27864, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1242⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨73, by decide⟩],
    22835961041601077976962162733693840967902167040⟩,
  ⟨⟨⟨![4116, 4892, 5488, 14304], 8⟩, [⟨![574, 574, 676, 1776], 1⟩, ⟨![456, 660, 708, 1776], 1⟩, ⟨![558, 558, 708, 1776], 1⟩, ⟨![558, 558, 684, 1800], 1⟩, ⟨![456, 660, 684, 1800], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![464, 660, 676, 1800], 1⟩, ⟨![562, 562, 676, 1800], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 4, 3], ![0, 7, 6, 4]], [
      ⟨⟨![⟨0, 25⟩, ⟨0, 9⟩, ⟨0, 68⟩], ⟨0, 65484⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩], ⟨58548, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3852⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨3852, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 55⟩, ⟨0, 43⟩], ⟨0, 85320⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨79, by decide⟩],
    22835961041601077976962162733693700230413811712⟩,
  ⟨⟨⟨![4948, 5724, 7216, 18112], 10⟩, [⟨![456, 558, 786, 1800], 1⟩, ⟨![456, 660, 676, 1808], 1⟩, ⟨![456, 660, 684, 1800], 1⟩, ⟨![558, 558, 684, 1800], 1⟩, ⟨![558, 558, 676, 1808], 1⟩, ⟨![507, 507, 786, 1800], 1⟩, ⟨![550, 550, 676, 1824], 1⟩, ⟨![495, 495, 786, 1824], 1⟩, ⟨![456, 644, 676, 1824], 1⟩, ⟨![456, 534, 786, 1824], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 5, 6, 7], ![0, 8, 1, 4], ![0, 8, 6, 4], ![0, 8, 6, 7], ![0, 8, 9, 7]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 94032⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 95856⟩⟩, [0, 1, 2], [3, 5, 6]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 43⟩], ⟨0, 89568⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 2365⟩, ⟨0, 2805⟩, ⟨0, 2193⟩], ⟨0, 4367328⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1155⟩, ⟨0, 715⟩, ⟨0, 559⟩], ⟨0, 1365024⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [2, 3, 4, 4, 5, 5], [6, 4, 4, 5, 5], [4, 4, 5, 5], [7, 6, 6], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨88, by decide⟩],
    22835961041601077976962162731387997959191789568⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0007_checked : w150D4Packet0007.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0007_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0007) 1679616000000 40749267 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0008 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3054, 3658, 4072, 10816], 6⟩, [⟨![562, 562, 676, 1800], 1⟩, ⟨![456, 660, 676, 1808], 1⟩, ⟨![558, 558, 684, 1800], 1⟩, ⟨![558, 558, 676, 1808], 1⟩, ⟨![456, 660, 684, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨2, by decide⟩],
    22835961041601077976962162731387857221703434240⟩,
  ⟨⟨⟨![4893, 5359, 7310, 18438], 10⟩, [⟨![456, 644, 676, 1824], 1⟩, ⟨![456, 611, 676, 1857], 1⟩, ⟨![1067, 1067, 1352, 3714], 2⟩, ⟨![957, 957, 1572, 3714], 2⟩, ⟨![456, 501, 786, 1857], 1⟩, ⟨![550, 550, 676, 1824], 1⟩, ⟨![495, 495, 786, 1824], 1⟩, ⟨![456, 534, 786, 1824], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 44⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨0, 13980⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨155, 0⟩, ⟨188, 0⟩], ⟨327684, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨13, 0⟩], ⟨19788, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 13⟩], ⟨0, 19788⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨94, 0⟩], ⟨73884, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 36672⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨8, by decide⟩],
    22835961041601077976962162730235076454584942592⟩,
  ⟨⟨⟨![4809, 5107, 7298, 18786], 10⟩, [⟨![456, 456, 786, 1902], 1⟩, ⟨![456, 456, 774, 1914], 1⟩, ⟨![456, 554, 676, 1914], 1⟩, ⟨![505, 505, 676, 1914], 1⟩, ⟨![456, 611, 676, 1857], 1⟩, ⟨![1067, 1067, 1352, 3714], 2⟩, ⟨![456, 501, 786, 1857], 1⟩, ⟨![957, 957, 1572, 3714], 2⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 6, 7], ![0, 4, 5, 7]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩], ⟨88674, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1698, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨2332, 0⟩, ⟨1078, 0⟩, ⟨1519, 0⟩], ⟨2748894, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨31, 0⟩], ⟨44430, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨0, 22⟩, ⟨0, 31⟩], ⟨0, 24366⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨13, by decide⟩],
    22835961041601077976962162729658615702281519104⟩,
  ⟨⟨⟨![3282, 3421, 4871, 13626], 7⟩, [⟨![456, 456, 774, 1914], 1⟩, ⟨![456, 456, 717, 1971], 1⟩, ⟨![456, 497, 676, 1971], 1⟩, ⟨![953, 953, 1352, 3942], 2⟩, ⟨![456, 554, 676, 1914], 1⟩, ⟨![505, 505, 676, 1914], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨98, 0⟩, ⟨98, 0⟩, ⟨41, 0⟩], ⟨121110, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨155, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨121110, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨16, by decide⟩],
    22835961041601077976962162729370385326129807360⟩,
  ⟨⟨⟨![2321, 2362, 3421, 9896], 5⟩, [⟨![456, 456, 676, 2012], 1⟩, ⟨![456, 456, 717, 1971], 1⟩, ⟨![456, 497, 676, 1971], 1⟩, ⟨![953, 953, 1352, 3942], 2⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨17, by decide⟩],
    22835961041601077976962162729226270138053951488⟩,
  ⟨⟨⟨![3555, 3825, 5058, 9162], 6⟩, [⟨![660, 660, 786, 1494], 1⟩, ⟨![660, 660, 900, 1380], 1⟩, ⟨![564, 564, 900, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩, ⟨![621, 621, 786, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 32⟩], ⟨0, 50232⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 19⟩, ⟨32, 0⟩], ⟨25152, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨20, by decide⟩],
    22835961041601076709311562648426565304758304768⟩,
  ⟨⟨⟨![3555, 4122, 6210, 11313], 7⟩, [⟨![456, 615, 900, 1629], 1⟩, ⟨![1071, 1071, 1800, 3258], 2⟩, ⟨![558, 558, 900, 1584], 1⟩, ⟨![558, 558, 855, 1629], 1⟩, ⟨![456, 660, 900, 1584], 1⟩, ⟨![456, 660, 855, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨19, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨29574, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨37440, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨23, by decide⟩],
    22835961041601076709311562574639729747609780224⟩,
  ⟨⟨⟨![5973, 6786, 9240, 17601], 11⟩, [⟨![621, 621, 786, 1572], 1⟩, ⟨![456, 660, 900, 1584], 1⟩, ⟨![456, 660, 855, 1629], 1⟩, ⟨![558, 558, 855, 1629], 1⟩, ⟨![558, 558, 900, 1584], 1⟩, ⟨![582, 660, 786, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![564, 564, 900, 1572], 1⟩, ⟨![1185, 1185, 1572, 3258], 2⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 5, 6, 1], ![0, 5, 7, 2], ![0, 8, 1, 4], ![0, 8, 6, 1], ![0, 9, 2, 3], ![0, 9, 7, 2]], [
      ⟨⟨![⟨1097, 0⟩, ⟨467, 0⟩, ⟨1428, 0⟩], ⟨2093652, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨42228, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨21, 0⟩], ⟨40104, 0⟩⟩, [0, 1, 2], [3, 5, 6]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 42⟩], ⟨0, 61578⟩⟩, [0, 1, 2], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 38⟩, ⟨13, 0⟩], ⟨0, 13380⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 32⟩, ⟨0, 13⟩], ⟨0, 38163⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 4842⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨34476, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 68⟩], ⟨0, 53448⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [2, 3, 4, 4, 5, 5], [6, 4, 4, 5, 5], [4, 4, 5, 5], [7, 6, 6], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨32, by decide⟩],
    22835961041601076709311562574639589010121424896⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0008_checked : w150D4Packet0008.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0008_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0008) 1679616000000 57013200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0009 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4518, 5187, 7806, 14889], 9⟩, [⟨![456, 615, 900, 1629], 1⟩, ⟨![456, 660, 855, 1629], 1⟩, ⟨![558, 558, 855, 1629], 1⟩, ⟨![558, 558, 798, 1686], 1⟩, ⟨![456, 660, 798, 1686], 1⟩, ⟨![1071, 1071, 1800, 3258], 2⟩, ⟨![507, 507, 900, 1686], 1⟩, ⟨![456, 558, 900, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 53⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 75678⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 29574⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 15⟩], ⟨0, 49914⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨15, 0⟩], ⟨49914, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨0, 34⟩, ⟨0, 53⟩], ⟨0, 101442⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1356⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨38, by decide⟩],
    22835961041601076709311562537746241600190676992⟩,
  ⟨⟨⟨![4770, 5505, 7236, 14889], 9⟩, [⟨![1185, 1185, 1572, 3258], 2⟩, ⟨![456, 660, 855, 1629], 1⟩, ⟨![558, 558, 855, 1629], 1⟩, ⟨![558, 558, 798, 1686], 1⟩, ⟨![456, 660, 798, 1686], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![468, 660, 786, 1686], 1⟩, ⟨![564, 564, 786, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 4, 3], ![0, 7, 6, 4]], [
      ⟨⟨![⟨0, 709⟩, ⟨165, 0⟩, ⟨0, 1564⟩], ⟨0, 1551624⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨91, 0⟩, ⟨0, 0⟩], ⟨80580, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 22818⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨22818, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 83⟩, ⟨0, 45⟩], ⟨0, 111210⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 13362⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨44, by decide⟩],
    22835961041601076709311562537746100862702321664⟩,
  ⟨⟨⟨![5931, 6645, 10026, 20598], 12⟩, [⟨![456, 558, 900, 1686], 1⟩, ⟨![456, 660, 786, 1698], 1⟩, ⟨![456, 660, 798, 1686], 1⟩, ⟨![558, 558, 798, 1686], 1⟩, ⟨![558, 558, 786, 1698], 1⟩, ⟨![507, 507, 900, 1686], 1⟩, ⟨![1071, 1071, 1572, 3486], 2⟩, ⟨![957, 957, 1800, 3486], 2⟩, ⟨![456, 615, 786, 1743], 1⟩, ⟨![456, 501, 900, 1743], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 5, 6, 7], ![0, 8, 1, 4], ![0, 8, 6, 4], ![0, 8, 6, 7], ![0, 8, 9, 7]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 17⟩], ⟨0, 33654⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩], ⟨0, 34566⟩⟩, [0, 1, 2], [3, 5, 6]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 53⟩, ⟨0, 34⟩], ⟨0, 84342⟩⟩, [0, 1, 2], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨19, 0⟩, ⟨0, 17⟩], ⟨0, 13362⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 15⟩, ⟨0, 34⟩], ⟨0, 63138⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 17⟩], ⟨0, 42936⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 106⟩, ⟨0, 30⟩, ⟨0, 15⟩], ⟨0, 78576⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [2, 3, 4, 4, 5, 5], [6, 4, 4, 5, 5], [4, 4, 5, 5], [7, 6, 6], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨53, by decide⟩],
    22835961041601076709311562519299497526481125376⟩,
  ⟨⟨⟨![3060, 3660, 4740, 10140], 6⟩, [⟨![564, 564, 786, 1686], 1⟩, ⟨![456, 660, 786, 1698], 1⟩, ⟨![558, 558, 798, 1686], 1⟩, ⟨![558, 558, 786, 1698], 1⟩, ⟨![456, 660, 798, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨32538, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨56, by decide⟩],
    22835961041601076709311562519299356788992770048⟩,
  ⟨⟨⟨![4833, 5175, 8430, 17562], 10⟩, [⟨![456, 615, 786, 1743], 1⟩, ⟨![456, 582, 786, 1776], 1⟩, ⟨![519, 519, 786, 1776], 1⟩, ⟨![462, 462, 900, 1776], 1⟩, ⟨![456, 468, 900, 1776], 1⟩, ⟨![1071, 1071, 1572, 3486], 2⟩, ⟨![957, 957, 1800, 3486], 2⟩, ⟨![456, 501, 900, 1743], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 7878⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨64, 0⟩, ⟨42, 0⟩, ⟨53, 0⟩], ⟨96672, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨38, 0⟩, ⟨49, 0⟩], ⟨79212, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 38⟩, ⟨0, 49⟩], ⟨0, 79212⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨38, 0⟩, ⟨53, 0⟩], ⟨47700, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 8730⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨62, by decide⟩],
    22835961041601076709311562510076125489626349568⟩,
  ⟨⟨⟨![3768, 4008, 6732, 14292], 8⟩, [⟨![456, 456, 900, 1788], 1⟩, ⟨![456, 456, 888, 1800], 1⟩, ⟨![456, 558, 786, 1800], 1⟩, ⟨![507, 507, 786, 1800], 1⟩, ⟨![456, 582, 786, 1776], 1⟩, ⟨![519, 519, 786, 1776], 1⟩, ⟨![456, 468, 900, 1776], 1⟩, ⟨![462, 462, 900, 1776], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 6, 7], ![0, 4, 5, 7]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨475, 0⟩, ⟨323, 0⟩, ⟨357, 0⟩], ⟨685188, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨21, 0⟩], ⟨36228, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 19⟩, ⟨0, 21⟩], ⟨0, 18900⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨67, by decide⟩],
    22835961041601076709311562505464439471198961664⟩,
  ⟨⟨⟨![2826, 3006, 4896, 10872], 6⟩, [⟨![456, 456, 888, 1800], 1⟩, ⟨![456, 456, 864, 1824], 1⟩, ⟨![456, 534, 786, 1824], 1⟩, ⟨![495, 495, 786, 1824], 1⟩, ⟨![456, 558, 786, 1800], 1⟩, ⟨![507, 507, 786, 1800], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨27048, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨27048, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨70, by decide⟩],
    22835961041601076709311562503158596462488584192⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0009_checked : w150D4Packet0009.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0009_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0009) 1679616000000 45585504 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0010 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3276, 3399, 5625, 12900], 7⟩, [⟨![456, 456, 864, 1824], 1⟩, ⟨![456, 456, 831, 1857], 1⟩, ⟨![456, 501, 786, 1857], 1⟩, ⟨![957, 957, 1572, 3714], 2⟩, ⟨![456, 534, 786, 1824], 1⟩, ⟨![495, 495, 786, 1824], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨15, 0⟩], ⟨36672, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨36672, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨73, by decide⟩],
    22835961041601076709311562502005674957881737216⟩,
  ⟨⟨⟨![2325, 2370, 3975, 9330], 5⟩, [⟨![456, 456, 786, 1902], 1⟩, ⟨![456, 456, 831, 1857], 1⟩, ⟨![456, 501, 786, 1857], 1⟩, ⟨![957, 957, 1572, 3714], 2⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨74, by decide⟩],
    22835961041601076709311562501429214205578313728⟩,
  ⟨⟨⟨![3366, 3762, 5436, 9036], 6⟩, [⟨![660, 660, 900, 1380], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![564, 564, 900, 1572], 1⟩, ⟨![558, 558, 912, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩, ⟨![660, 660, 912, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 5, 1, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 15300⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩], ⟨16620, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨77, by decide⟩],
    22835961041601076075486262534311864556406702080⟩,
  ⟨⟨⟨![5070, 5784, 9060, 16086], 10⟩, [⟨![456, 615, 900, 1629], 1⟩, ⟨![456, 660, 900, 1584], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![558, 558, 912, 1572], 1⟩, ⟨![558, 558, 900, 1584], 1⟩, ⟨![1071, 1071, 1800, 3258], 2⟩, ⟨![1059, 1059, 1824, 3258], 2⟩, ⟨![456, 603, 912, 1629], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 6, 3], ![0, 5, 3, 4], ![0, 7, 2, 3], ![0, 7, 6, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 14388⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 29574⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨15, 0⟩], ⟨9216, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨0, 9216⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨53, 0⟩], ⟨48336, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 58350⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨0, by decide⟩],
    22835961041601076075486262460525028999258177536⟩,
  ⟨⟨⟨![3060, 3660, 5424, 9456], 6⟩, [⟨![564, 564, 900, 1572], 1⟩, ⟨![456, 660, 900, 1584], 1⟩, ⟨![558, 558, 912, 1572], 1⟩, ⟨![558, 558, 900, 1584], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨34476, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨3, by decide⟩],
    22835961041601076075486262460524888261769822208⟩,
  ⟨⟨⟨![4962, 5460, 9060, 16518], 10⟩, [⟨![456, 615, 900, 1629], 1⟩, ⟨![456, 558, 900, 1686], 1⟩, ⟨![507, 507, 900, 1686], 1⟩, ⟨![501, 501, 912, 1686], 1⟩, ⟨![456, 546, 912, 1686], 1⟩, ⟨![1071, 1071, 1800, 3258], 2⟩, ⟨![1059, 1059, 1824, 3258], 2⟩, ⟨![456, 603, 912, 1629], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨11676, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨34, 0⟩, ⟨53, 0⟩], ⟨101442, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨24984, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 24984⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨53, 0⟩], ⟨48336, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 38229⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨9, by decide⟩],
    22835961041601076075486262423631540851839074304⟩,
  ⟨⟨⟨![4734, 5004, 9060, 17202], 10⟩, [⟨![456, 558, 900, 1686], 1⟩, ⟨![456, 501, 900, 1743], 1⟩, ⟨![957, 957, 1800, 3486], 2⟩, ⟨![945, 945, 1824, 3486], 2⟩, ⟨![456, 489, 912, 1743], 1⟩, ⟨![507, 507, 900, 1686], 1⟩, ⟨![501, 501, 912, 1686], 1⟩, ⟨![456, 546, 912, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨11, 0⟩], ⟨6252, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨15, 0⟩, ⟨34, 0⟩], ⟨63138, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨24756, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 24756⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨15504, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 38382⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨15, by decide⟩],
    22835961041601076075486262405184796778129522688⟩,
  ⟨⟨⟨![4188, 4278, 8148, 15786], 9⟩, [⟨![456, 501, 900, 1743], 1⟩, ⟨![456, 456, 912, 1776], 1⟩, ⟨![456, 468, 900, 1776], 1⟩, ⟨![462, 462, 900, 1776], 1⟩, ⟨![957, 957, 1800, 3486], 2⟩, ⟨![945, 945, 1824, 3486], 2⟩, ⟨![456, 489, 912, 1743], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 1], ![0, 6, 5, 1]], [
      ⟨⟨![⟨26, 0⟩, ⟨4, 0⟩, ⟨15, 0⟩], ⟨27360, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨15, 0⟩], ⟨17328, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨15, 0⟩], ⟨13680, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 1], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨19, by decide⟩],
    22835961041601076075486262395961424741274746880⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0010_checked : w150D4Packet0010.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0010_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0010) 1679616000000 10407528 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0011 : List (ChamberPacket 3) := [
  ⟨⟨⟨![1830, 1842, 3612, 7116], 4⟩, [⟨![456, 456, 900, 1788], 1⟩, ⟨![456, 456, 912, 1776], 1⟩, ⟨![456, 468, 900, 1776], 1⟩, ⟨![462, 462, 900, 1776], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨20, by decide⟩],
    22835961041601076075486262391349738722847358976⟩,
  ⟨⟨⟨![2514, 2598, 3972, 5316], 4⟩, [⟨![660, 660, 1014, 1266], 1⟩, ⟨![660, 660, 930, 1350], 1⟩, ⟨![618, 618, 1014, 1350], 1⟩, ⟨![576, 660, 1014, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨21, by decide⟩],
    22835961041601075758573612919976371659203477504⟩,
  ⟨⟨⟨![3681, 3867, 5898, 8154], 6⟩, [⟨![660, 660, 930, 1350], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![609, 609, 1014, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![618, 618, 1014, 1350], 1⟩, ⟨![576, 660, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩], ⟨34290, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨20, 0⟩, ⟨17, 0⟩], ⟨38250, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨24, by decide⟩],
    22835961041601075758573612624828466479850651648⟩,
  ⟨⟨⟨![1926, 2436, 3954, 6084], 4⟩, [⟨![456, 660, 1014, 1470], 1⟩, ⟨![456, 558, 1014, 1572], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![558, 558, 1014, 1470], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨25, by decide⟩],
    22835961041601075758573612477254654902540435456⟩,
  ⟨⟨⟨![2535, 2841, 4866, 7758], 5⟩, [⟨![507, 507, 1014, 1572], 1⟩, ⟨![558, 558, 912, 1572], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![558, 558, 1014, 1470], 1⟩, ⟨![456, 558, 1014, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨27, by decide⟩],
    22835961041601075758573612477254654919719256064⟩,
  ⟨⟨⟨![2688, 3198, 4866, 7248], 5⟩, [⟨![456, 660, 1014, 1470], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![558, 558, 1014, 1470], 1⟩, ⟨![456, 660, 912, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3144⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨29, by decide⟩],
    22835961041601075758573612477254514165052080128⟩,
  ⟨⟨⟨![2232, 2436, 3750, 5982], 4⟩, [⟨![558, 558, 912, 1572], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![558, 558, 1014, 1470], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨30, by decide⟩],
    22835961041601075758573612477254514182230900736⟩,
  ⟨⟨⟨![2385, 2487, 3954, 5574], 4⟩, [⟨![609, 609, 1014, 1368], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![558, 558, 1014, 1470], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨31, by decide⟩],
    22835961041601075758573612477254513890174238720⟩,
  ⟨⟨⟨![4905, 5403, 9630, 16062], 10⟩, [⟨![456, 660, 912, 1572], 1⟩, ⟨![456, 603, 912, 1629], 1⟩, ⟨![1059, 1059, 1824, 3258], 2⟩, ⟨![957, 957, 2028, 3258], 2⟩, ⟨![456, 501, 1014, 1629], 1⟩, ⟨![558, 558, 912, 1572], 1⟩, ⟨![507, 507, 1014, 1572], 1⟩, ⟨![456, 558, 1014, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 68⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨0, 17328⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨87, 0⟩, ⟨49, 0⟩, ⟨68, 0⟩], ⟨134028, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨53, 0⟩], ⟨86280, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 53⟩], ⟨0, 86280⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 47748⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨37, by decide⟩],
    22835961041601075758573612403467678625082376192⟩,
  ⟨⟨⟨![4797, 5079, 9618, 16506], 10⟩, [⟨![456, 456, 1014, 1674], 1⟩, ⟨![456, 456, 1002, 1686], 1⟩, ⟨![456, 546, 912, 1686], 1⟩, ⟨![501, 501, 912, 1686], 1⟩, ⟨![456, 603, 912, 1629], 1⟩, ⟨![1059, 1059, 1824, 3258], 2⟩, ⟨![456, 501, 1014, 1629], 1⟩, ⟨![957, 957, 2028, 3258], 2⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 6, 7], ![0, 4, 5, 7]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨30714, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1926, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨1156, 0⟩, ⟨510, 0⟩, ⟨735, 0⟩], ⟨1504986, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨49, 0⟩], ⟨80694, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 34⟩, ⟨0, 49⟩], ⟨0, 49686⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨42, by decide⟩],
    22835961041601075758573612366574190477663272960⟩,
  ⟨⟨⟨![3270, 3393, 6507, 12030], 7⟩, [⟨![456, 456, 1002, 1686], 1⟩, ⟨![456, 456, 945, 1743], 1⟩, ⟨![456, 489, 912, 1743], 1⟩, ⟨![945, 945, 1824, 3486], 2⟩, ⟨![456, 546, 912, 1686], 1⟩, ⟨![501, 501, 912, 1686], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨11, 0⟩], ⟨38382, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨38382, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨45, by decide⟩],
    22835961041601075758573612348127446403953721344⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0011_checked : w150D4Packet0011.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0011_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0011) 1679616000000 76304349 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0012 : List (ChamberPacket 3) := [
  ⟨⟨⟨![2313, 2346, 4593, 8748], 5⟩, [⟨![456, 456, 912, 1776], 1⟩, ⟨![456, 456, 945, 1743], 1⟩, ⟨![456, 489, 912, 1743], 1⟩, ⟨![945, 945, 1824, 3486], 2⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨46, by decide⟩],
    22835961041601075758573612338904074367098945536⟩,
  ⟨⟨⟨![2586, 2622, 4428, 4764], 4⟩, [⟨![660, 660, 1116, 1164], 1⟩, ⟨![660, 660, 1080, 1200], 1⟩, ⟨![642, 642, 1116, 1200], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨47, by decide⟩],
    22835961041601075600117288481743506830821228544⟩,
  ⟨⟨⟨![4821, 5127, 8586, 10266], 8⟩, [⟨![660, 660, 1014, 1266], 1⟩, ⟨![618, 618, 1014, 1350], 1⟩, ⟨![576, 660, 1014, 1350], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩, ⟨![567, 567, 1116, 1350], 1⟩, ⟨![642, 642, 1116, 1200], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩, ⟨![660, 660, 1080, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 5, 6]], [
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨31, 0⟩], ⟨31434, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨31, 0⟩], ⟨53874, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2334, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 476⟩, ⟨0, 93⟩], ⟨0, 442122⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨6, 0⟩], ⟨28524, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨52, by decide⟩],
    22835961041601075600117287891447696472115576832⟩,
  ⟨⟨⟨![4416, 4992, 8520, 10872], 8⟩, [⟨![618, 618, 1014, 1350], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![609, 609, 1014, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![558, 558, 1116, 1368], 1⟩, ⟨![576, 660, 1014, 1350], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩, ⟨![567, 567, 1116, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 5, 1, 3], ![0, 5, 6, 1], ![0, 7, 1, 4], ![0, 7, 6, 1]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨10, 0⟩, ⟨7, 0⟩], ⟨17604, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨20, 0⟩], ⟨41292, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨7, 0⟩], ⟨0, 3408⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨37, 0⟩, ⟨34, 0⟩], ⟨76500, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨58, by decide⟩],
    22835961041601075600117287596299791292762750976⟩,
  ⟨⟨⟨![2382, 2892, 5274, 7452], 5⟩, [⟨![456, 660, 1014, 1470], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![456, 456, 1116, 1572], 1⟩, ⟨![558, 558, 1014, 1470], 1⟩, ⟨![456, 558, 1014, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3144⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨60, by decide⟩],
    22835961041601075600117287448725979715452534784⟩,
  ⟨⟨⟨![1977, 2079, 4158, 6186], 4⟩, [⟨![507, 507, 1014, 1572], 1⟩, ⟨![456, 558, 1014, 1572], 1⟩, ⟨![456, 456, 1116, 1572], 1⟩, ⟨![558, 558, 1014, 1470], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨61, by decide⟩],
    22835961041601075600117287448725979732631355392⟩,
  ⟨⟨⟨![2028, 2232, 4362, 5778], 4⟩, [⟨![558, 558, 1116, 1368], 1⟩, ⟨![456, 456, 1116, 1572], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![558, 558, 1014, 1470], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨62, by decide⟩],
    22835961041601075600117287448725979440574693376⟩,
  ⟨⟨⟨![2028, 2538, 4158, 5676], 4⟩, [⟨![456, 660, 1014, 1470], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![558, 558, 1014, 1470], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨63, by decide⟩],
    22835961041601075600117287448725838977964179456⟩,
  ⟨⟨⟨![2739, 3045, 5274, 6942], 5⟩, [⟨![609, 609, 1014, 1368], 1⟩, ⟨![558, 558, 1116, 1368], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![558, 558, 1014, 1470], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨65, by decide⟩],
    22835961041601075600117287448725838703086338048⟩,
  ⟨⟨⟨![3288, 3435, 7245, 11232], 7⟩, [⟨![456, 456, 1116, 1572], 1⟩, ⟨![456, 456, 1059, 1629], 1⟩, ⟨![456, 501, 1014, 1629], 1⟩, ⟨![957, 957, 2028, 3258], 2⟩, ⟨![456, 558, 1014, 1572], 1⟩, ⟨![507, 507, 1014, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨15, 0⟩], ⟨47748, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨47748, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨68, by decide⟩],
    22835961041601075600117287374939003437994475520⟩,
  ⟨⟨⟨![2325, 2370, 5115, 8190], 5⟩, [⟨![456, 456, 1014, 1674], 1⟩, ⟨![456, 456, 1059, 1629], 1⟩, ⟨![456, 501, 1014, 1629], 1⟩, ⟨![957, 957, 2028, 3258], 2⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨69, by decide⟩],
    22835961041601075600117287338045515290575372288⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0012_checked : w150D4Packet0012.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0012_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0012) 1679616000000 76514787 = true := by decide +kernel

end Goldbach.DS7.Finite

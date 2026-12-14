import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data021

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data048 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0035 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4910, 5700, 6000, 6150, 6500, 6740], 10⟩, [⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨18, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨18, 0⟩], ⟨54432, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨38, 0⟩, ⟨41, 0⟩, ⟨36, 0⟩], ⟨112212, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨36, 0⟩], ⟨112212, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨12, 0⟩], ⟨37404, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722716428517437488827203657117054533372147131518334107796457531184705071762924109824⟩,
  ⟨⟨⟨![6332, 6468, 6740, 7716, 7852, 8092], 12⟩, [⟨![536, 536, 536, 660, 660, 672], 1⟩, ⟨![1604, 1604, 1604, 1980, 1980, 2028], 3⟩, ⟨![558, 558, 558, 625, 625, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩, ⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨11, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨33280, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨102480, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 102480⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 33⟩, ⟨0, 37⟩], ⟨0, 102480⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722716428517437704454120848487894300281598464648997137359423525659152663761821630464⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0035_fast : w150D6Packet0035.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0035_checked : w150D6Packet0035.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0035_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0035_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0035) 32651735040000000000000 191222678400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0036Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10712, 12400, 13360, 13916, 13976, 14836], 22⟩, [⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 5, 6], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 10, 5, 6], ![0, 1, 8, 10, 11, 6], ![0, 1, 10, 5, 6, 7], ![0, 1, 10, 11, 6, 7], ![0, 1, 10, 11, 12, 7], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 5, 6], ![0, 13, 2, 5, 6, 7], ![0, 13, 14, 2, 3, 6], ![0, 13, 14, 2, 6, 7], ![0, 13, 14, 15, 2, 7], ![0, 16, 17, 1, 2, 7], ![0, 16, 17, 1, 12, 7], ![0, 16, 17, 15, 2, 7], ![0, 16, 14, 2, 3, 6], ![0, 16, 14, 2, 6, 7], ![0, 16, 14, 15, 2, 7], ![0, 16, 1, 2, 3, 6], ![0, 16, 1, 2, 6, 7], ![0, 16, 1, 8, 3, 6], ![0, 16, 1, 8, 11, 6], ![0, 16, 1, 11, 6, 7], ![0, 16, 1, 11, 12, 7]], [
      ⟨⟨![⟨4, 0⟩, ⟨28, 0⟩, ⟨32, 0⟩, ⟨0, 11⟩, ⟨39, 0⟩], ⟨54864, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨0, 11⟩, ⟨39, 0⟩], ⟨54864, 0⟩⟩, [0, 1, 24], [2, 25]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩, ⟨42, 0⟩], ⟨92616, 0⟩⟩, [0, 1, 2, 24, 25], [3, 4, 5, 6, 7, 8, 26, 27]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [0, 1, 2, 3, 4, 5, 18, 24, 25, 26], [6, 7, 8, 9, 10, 11, 19, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19], [12, 13, 14, 15, 16, 17, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩, ⟨8, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨13716, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨27, 0⟩, ⟨25, 0⟩, ⟨26, 0⟩, ⟨42, 0⟩], ⟨92616, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 3⟩], ⟨0, 16488⟩⟩, [3, 4, 5, 6, 7, 8, 26, 27], [9, 10, 11, 28, 29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨0, 3⟩], ⟨0, 16488⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨19, 0⟩, ⟨20, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩], ⟨48852, 0⟩⟩, [7, 9], [8, 10, 11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨26, 0⟩, ⟨36, 0⟩], ⟨97704, 0⟩⟩, [10, 28], [11, 29]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 49716⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 49716⟩⟩, [12, 13, 15, 21], [14, 16, 22]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 49716⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨62520, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 49716⟩⟩, [15, 16, 21, 22], [17, 23]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 42⟩, ⟨0, 42⟩], ⟨0, 125040⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 27432⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 6, 6, 3, 3, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 3, 3, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 8, 8, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [3, 4, 16, 16, 16, 17, 17, 17, 17, 17, 17], [4, 16, 16, 16, 17, 17, 17, 17, 17, 17], [16, 16, 16, 17, 17, 17, 17, 17, 17], [12, 15, 18, 18, 18, 18, 18, 18], [15, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18], [1, 2, 2, 3, 3], [2, 2, 3, 3], [3, 7, 7], [7, 7], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722716428517437488774547498728572469249826590004920045221677151279728634406954336256⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_misc : w150D6Packet0036Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_vertices01 : sliceAll w150D6Packet0036Packet.geometry.vertices (fastVertexTest w150D6Packet0036Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_vertices02 : sliceAll w150D6Packet0036Packet.geometry.vertices (fastVertexTest w150D6Packet0036Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_vertices03 : sliceAll w150D6Packet0036Packet.geometry.vertices (fastVertexTest w150D6Packet0036Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_vertices04 : sliceAll w150D6Packet0036Packet.geometry.vertices (fastVertexTest w150D6Packet0036Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_vertices05 : sliceAll w150D6Packet0036Packet.geometry.vertices (fastVertexTest w150D6Packet0036Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_vertices_all : sliceLedger w150D6Packet0036Packet.geometry.vertices (fastVertexTest w150D6Packet0036Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0036_vertices01, w150D6Packet0036_vertices02, w150D6Packet0036_vertices03, w150D6Packet0036_vertices04, w150D6Packet0036_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_vertices_all_standard : sliceLedger w150D6Packet0036Packet.geometry.vertices (w150D6Packet0036Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0036_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_planes01 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_planes02 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_planes03 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_planes04 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_planes05 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_planes06 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_planes07 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 18 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_planes_all : sliceLedger w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0036_planes01, w150D6Packet0036_planes02, w150D6Packet0036_planes03, w150D6Packet0036_planes04, w150D6Packet0036_planes05, w150D6Packet0036_planes06, w150D6Packet0036_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_pairs01 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_pairs02 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_pairs03 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_pairs04 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_pairs05 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_pairs06 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_pairs07 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_pairs08 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_pairs_all : sliceLedger (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0036_pairs01, w150D6Packet0036_pairs02, w150D6Packet0036_pairs03, w150D6Packet0036_pairs04, w150D6Packet0036_pairs05, w150D6Packet0036_pairs06, w150D6Packet0036_pairs07, w150D6Packet0036_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_volumes01 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_volumes02 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_volumes03 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_volumes04 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_volumes05 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_volumes06 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_volumes07 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_volumes08 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_volumes09 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_volumes10 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_volumes_all : sliceLedger (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0036_volumes01, w150D6Packet0036_volumes02, w150D6Packet0036_volumes03, w150D6Packet0036_volumes04, w150D6Packet0036_volumes05, w150D6Packet0036_volumes06, w150D6Packet0036_volumes07, w150D6Packet0036_volumes08, w150D6Packet0036_volumes09, w150D6Packet0036_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0036 : List (ChamberPacket 5) := [w150D6Packet0036Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_checked : w150D6Packet0036.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0036_misc w150D6Packet0036_vertices_all_standard w150D6Packet0036_planes_all w150D6Packet0036_pairs_all w150D6Packet0036_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0036_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0036) 32651735040000000000000 23214720000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0037Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9010, 10148, 10768, 11174, 11564, 12136], 18⟩, [⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 3], ![0, 1, 8, 2, 6, 7], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 3, 4], ![0, 9, 2, 6, 7, 3], ![0, 9, 13, 10, 11, 4], ![0, 9, 13, 10, 3, 4], ![0, 9, 13, 14, 10, 3], ![0, 9, 13, 14, 7, 3], ![0, 9, 13, 6, 3, 4], ![0, 9, 13, 6, 7, 3], ![0, 15, 9, 13, 6, 7], ![0, 15, 9, 13, 14, 7], ![0, 15, 9, 2, 6, 7], ![0, 15, 8, 2, 6, 7]], [
      ⟨⟨![⟨41, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨49716, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨54180, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨18, 0⟩], ⟨54432, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨49716, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨26, 0⟩, ⟨36, 0⟩], ⟨97704, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 19⟩, ⟨0, 20⟩, ⟨0, 13⟩, ⟨0, 18⟩], ⟨0, 48852⟩⟩, [4, 5, 10], [6, 11]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 13⟩, ⟨0, 18⟩], ⟨0, 47736⟩⟩, [4, 5, 6, 10, 11, 12], [7, 8, 9, 13, 14, 15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨16488, 0⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 6⟩], ⟨0, 12600⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 95⟩, ⟨0, 95⟩, ⟨0, 13⟩, ⟨0, 78⟩], ⟨0, 172728⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨234, 0⟩, ⟨247, 0⟩, ⟨247, 0⟩, ⟨247, 0⟩, ⟨252, 0⟩], ⟨719496, 0⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 91⟩, ⟨0, 99⟩, ⟨0, 13⟩, ⟨0, 78⟩], ⟨0, 172728⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨16488, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 234⟩, ⟨0, 253⟩, ⟨0, 241⟩, ⟨0, 247⟩, ⟨0, 252⟩], ⟨0, 719496⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨117816, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 117816⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 41⟩, ⟨0, 38⟩], ⟨0, 115836⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [6, 13, 13, 7, 7, 9, 9, 9, 9], [13, 13, 7, 7, 9, 9, 9, 9], [7, 14, 14, 9, 9, 9, 9], [14, 14, 9, 9, 9, 9], [12, 9, 9, 9, 9], [9, 9, 9, 9], [15, 16, 17], [16, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722716428517437488774547511282775940023188117676498891637009983484430516135768621056⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_misc : w150D6Packet0037Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_vertices01 : sliceAll w150D6Packet0037Packet.geometry.vertices (fastVertexTest w150D6Packet0037Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_vertices02 : sliceAll w150D6Packet0037Packet.geometry.vertices (fastVertexTest w150D6Packet0037Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_vertices03 : sliceAll w150D6Packet0037Packet.geometry.vertices (fastVertexTest w150D6Packet0037Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_vertices04 : sliceAll w150D6Packet0037Packet.geometry.vertices (fastVertexTest w150D6Packet0037Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_vertices_all : sliceLedger w150D6Packet0037Packet.geometry.vertices (fastVertexTest w150D6Packet0037Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0037_vertices01, w150D6Packet0037_vertices02, w150D6Packet0037_vertices03, w150D6Packet0037_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_vertices_all_standard : sliceLedger w150D6Packet0037Packet.geometry.vertices (w150D6Packet0037Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0037_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_planes01 : sliceAll w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_planes02 : sliceAll w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_planes03 : sliceAll w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_planes04 : sliceAll w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_planes05 : sliceAll w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_planes06 : sliceAll w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_planes_all : sliceLedger w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0037_planes01, w150D6Packet0037_planes02, w150D6Packet0037_planes03, w150D6Packet0037_planes04, w150D6Packet0037_planes05, w150D6Packet0037_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_pairs01 : sliceAll (List.range w150D6Packet0037Packet.geometry.faces.length) w150D6Packet0037Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_pairs02 : sliceAll (List.range w150D6Packet0037Packet.geometry.faces.length) w150D6Packet0037Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_pairs03 : sliceAll (List.range w150D6Packet0037Packet.geometry.faces.length) w150D6Packet0037Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_pairs04 : sliceAll (List.range w150D6Packet0037Packet.geometry.faces.length) w150D6Packet0037Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_pairs05 : sliceAll (List.range w150D6Packet0037Packet.geometry.faces.length) w150D6Packet0037Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_pairs_all : sliceLedger (List.range w150D6Packet0037Packet.geometry.faces.length) w150D6Packet0037Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0037_pairs01, w150D6Packet0037_pairs02, w150D6Packet0037_pairs03, w150D6Packet0037_pairs04, w150D6Packet0037_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_volumes01 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_volumes02 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_volumes03 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_volumes04 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_volumes05 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_volumes06 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_volumes07 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_volumes_all : sliceLedger (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0037_volumes01, w150D6Packet0037_volumes02, w150D6Packet0037_volumes03, w150D6Packet0037_volumes04, w150D6Packet0037_volumes05, w150D6Packet0037_volumes06, w150D6Packet0037_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0037 : List (ChamberPacket 5) := [w150D6Packet0037Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_checked : w150D6Packet0037.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0037_misc w150D6Packet0037_vertices_all_standard w150D6Packet0037_planes_all w150D6Packet0037_pairs_all w150D6Packet0037_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0037_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0037) 32651735040000000000000 111231744000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0038Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9164, 10006, 10618, 11285, 11591, 12136], 18⟩, [⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 13, 8, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 14, 3, 4, 5], ![0, 9, 14, 11, 4, 5], ![0, 9, 14, 11, 12, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 14, 11, 4, 5], ![0, 15, 14, 11, 12, 5]], [
      ⟨⟨![⟨39, 0⟩, ⟨40, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨43, 0⟩], ⟨117816, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 2760⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 13⟩], ⟨0, 36888⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨40, 0⟩, ⟨40, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨117816, 0⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨117816, 0⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 5520⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9912⟩⟩, [4, 5, 6, 7, 8, 11], [9, 10, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 10⟩], ⟨0, 26976⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 11040⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 53952⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨64872, 0⟩⟩, [9, 14, 18], [10, 15, 19]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨38, 0⟩, ⟨38, 0⟩], ⟨107904, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨64872, 0⟩⟩, [13, 17], [14, 15, 18, 19]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨33, 0⟩, ⟨49, 0⟩], ⟨64872, 0⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [4, 6, 6, 8, 8, 9, 9, 9, 7, 7, 7, 7], [6, 6, 8, 8, 9, 9, 9, 7, 7, 7, 7], [10, 11, 11, 9, 9, 9, 7, 7, 7, 7], [11, 11, 9, 9, 9, 7, 7, 7, 7], [6, 9, 9, 9, 7, 7, 7, 7], [9, 9, 9, 7, 7, 7, 7], [12, 12, 7, 7, 7, 7], [10, 7, 7, 7, 7], [7, 7, 7, 7], [13, 13, 13], [12, 12], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722716428517437488774547511282775942946191392338304728044340963290768887314043109376⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_misc : w150D6Packet0038Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_vertices01 : sliceAll w150D6Packet0038Packet.geometry.vertices (fastVertexTest w150D6Packet0038Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_vertices02 : sliceAll w150D6Packet0038Packet.geometry.vertices (fastVertexTest w150D6Packet0038Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_vertices03 : sliceAll w150D6Packet0038Packet.geometry.vertices (fastVertexTest w150D6Packet0038Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_vertices04 : sliceAll w150D6Packet0038Packet.geometry.vertices (fastVertexTest w150D6Packet0038Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_vertices_all : sliceLedger w150D6Packet0038Packet.geometry.vertices (fastVertexTest w150D6Packet0038Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0038_vertices01, w150D6Packet0038_vertices02, w150D6Packet0038_vertices03, w150D6Packet0038_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_vertices_all_standard : sliceLedger w150D6Packet0038Packet.geometry.vertices (w150D6Packet0038Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0038_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_planes01 : sliceAll w150D6Packet0038Packet.geometry.planes (fun G => G.check w150D6Packet0038Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_planes02 : sliceAll w150D6Packet0038Packet.geometry.planes (fun G => G.check w150D6Packet0038Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_planes03 : sliceAll w150D6Packet0038Packet.geometry.planes (fun G => G.check w150D6Packet0038Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_planes04 : sliceAll w150D6Packet0038Packet.geometry.planes (fun G => G.check w150D6Packet0038Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_planes05 : sliceAll w150D6Packet0038Packet.geometry.planes (fun G => G.check w150D6Packet0038Packet.geometry) 12 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_planes_all : sliceLedger w150D6Packet0038Packet.geometry.planes (fun G => G.check w150D6Packet0038Packet.geometry) 0 [3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0038_planes01, w150D6Packet0038_planes02, w150D6Packet0038_planes03, w150D6Packet0038_planes04, w150D6Packet0038_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_pairs01 : sliceAll (List.range w150D6Packet0038Packet.geometry.faces.length) w150D6Packet0038Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_pairs02 : sliceAll (List.range w150D6Packet0038Packet.geometry.faces.length) w150D6Packet0038Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_pairs03 : sliceAll (List.range w150D6Packet0038Packet.geometry.faces.length) w150D6Packet0038Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_pairs04 : sliceAll (List.range w150D6Packet0038Packet.geometry.faces.length) w150D6Packet0038Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_pairs05 : sliceAll (List.range w150D6Packet0038Packet.geometry.faces.length) w150D6Packet0038Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_pairs_all : sliceLedger (List.range w150D6Packet0038Packet.geometry.faces.length) w150D6Packet0038Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0038_pairs01, w150D6Packet0038_pairs02, w150D6Packet0038_pairs03, w150D6Packet0038_pairs04, w150D6Packet0038_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_volumes01 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_volumes02 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_volumes03 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_volumes04 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_volumes05 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_volumes06 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_volumes07 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_volumes_all : sliceLedger (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0038_volumes01, w150D6Packet0038_volumes02, w150D6Packet0038_volumes03, w150D6Packet0038_volumes04, w150D6Packet0038_volumes05, w150D6Packet0038_volumes06, w150D6Packet0038_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0038 : List (ChamberPacket 5) := [w150D6Packet0038Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_checked : w150D6Packet0038.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0038_misc w150D6Packet0038_vertices_all_standard w150D6Packet0038_planes_all w150D6Packet0038_pairs_all w150D6Packet0038_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0038_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0038) 32651735040000000000000 236454345600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0039Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8324, 8686, 9250, 10137, 10419, 10784], 16⟩, [⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![558, 558, 558, 625, 625, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 13, 8, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 14, 3, 4, 5], ![0, 9, 14, 11, 4, 5], ![0, 9, 14, 11, 12, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 14, 11, 4, 5], ![0, 15, 14, 11, 12, 5]], [
      ⟨⟨![⟨35, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨35, 0⟩, ⟨39, 0⟩], ⟨106104, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨22440, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11], [9, 10, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨106104, 0⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨106104, 0⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨22440, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 37⟩], ⟨0, 99132⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨22440, 0⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 99132⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 37⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [9, 14, 18], [10, 15, 19]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨34, 0⟩, ⟨32, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨99132, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [13, 17], [14, 15, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨0, 45756⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 5, 5, 5, 5, 5, 5, 2, 2, 2, 6, 6, 6, 6], [4, 5, 5, 5, 5, 5, 5, 2, 2, 2, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 2, 2, 2, 6, 6, 6, 6], [4, 2, 2, 7, 7, 8, 8, 8, 6, 6, 6, 6], [2, 2, 7, 7, 8, 8, 8, 6, 6, 6, 6], [9, 10, 10, 8, 8, 8, 6, 6, 6, 6], [10, 10, 8, 8, 8, 6, 6, 6, 6], [2, 8, 8, 8, 6, 6, 6, 6], [8, 8, 8, 6, 6, 6, 6], [11, 11, 6, 6, 6, 6], [9, 6, 6, 6, 6], [6, 6, 6, 6], [12, 12, 12], [11, 11], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722716428517437488774547511282775942945477768491951748262268145334572814932939636736⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_misc : w150D6Packet0039Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_vertices01 : sliceAll w150D6Packet0039Packet.geometry.vertices (fastVertexTest w150D6Packet0039Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_vertices02 : sliceAll w150D6Packet0039Packet.geometry.vertices (fastVertexTest w150D6Packet0039Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_vertices03 : sliceAll w150D6Packet0039Packet.geometry.vertices (fastVertexTest w150D6Packet0039Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_vertices04 : sliceAll w150D6Packet0039Packet.geometry.vertices (fastVertexTest w150D6Packet0039Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_vertices_all : sliceLedger w150D6Packet0039Packet.geometry.vertices (fastVertexTest w150D6Packet0039Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0039_vertices01, w150D6Packet0039_vertices02, w150D6Packet0039_vertices03, w150D6Packet0039_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_vertices_all_standard : sliceLedger w150D6Packet0039Packet.geometry.vertices (w150D6Packet0039Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0039_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_planes01 : sliceAll w150D6Packet0039Packet.geometry.planes (fun G => G.check w150D6Packet0039Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_planes02 : sliceAll w150D6Packet0039Packet.geometry.planes (fun G => G.check w150D6Packet0039Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_planes03 : sliceAll w150D6Packet0039Packet.geometry.planes (fun G => G.check w150D6Packet0039Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_planes04 : sliceAll w150D6Packet0039Packet.geometry.planes (fun G => G.check w150D6Packet0039Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_planes05 : sliceAll w150D6Packet0039Packet.geometry.planes (fun G => G.check w150D6Packet0039Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_planes_all : sliceLedger w150D6Packet0039Packet.geometry.planes (fun G => G.check w150D6Packet0039Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0039_planes01, w150D6Packet0039_planes02, w150D6Packet0039_planes03, w150D6Packet0039_planes04, w150D6Packet0039_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_pairs01 : sliceAll (List.range w150D6Packet0039Packet.geometry.faces.length) w150D6Packet0039Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_pairs02 : sliceAll (List.range w150D6Packet0039Packet.geometry.faces.length) w150D6Packet0039Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_pairs03 : sliceAll (List.range w150D6Packet0039Packet.geometry.faces.length) w150D6Packet0039Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_pairs04 : sliceAll (List.range w150D6Packet0039Packet.geometry.faces.length) w150D6Packet0039Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_pairs05 : sliceAll (List.range w150D6Packet0039Packet.geometry.faces.length) w150D6Packet0039Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_pairs_all : sliceLedger (List.range w150D6Packet0039Packet.geometry.faces.length) w150D6Packet0039Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0039_pairs01, w150D6Packet0039_pairs02, w150D6Packet0039_pairs03, w150D6Packet0039_pairs04, w150D6Packet0039_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_volumes01 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_volumes02 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_volumes03 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_volumes04 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_volumes05 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_volumes06 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_volumes07 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_volumes_all : sliceLedger (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0039_volumes01, w150D6Packet0039_volumes02, w150D6Packet0039_volumes03, w150D6Packet0039_volumes04, w150D6Packet0039_volumes05, w150D6Packet0039_volumes06, w150D6Packet0039_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0039 : List (ChamberPacket 5) := [w150D6Packet0039Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_checked : w150D6Packet0039.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0039_misc w150D6Packet0039_vertices_all_standard w150D6Packet0039_planes_all w150D6Packet0039_pairs_all w150D6Packet0039_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0039_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0039) 32651735040000000000000 62914752000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0040Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10956, 12296, 13652, 13708, 13748, 14840], 22⟩, [⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 7, 5], ![0, 1, 6, 4, 8, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 11, 4, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 4, 7, 5], ![0, 13, 6, 4, 8, 7], ![0, 13, 11, 14, 7, 5], ![0, 13, 11, 14, 12, 5], ![0, 13, 11, 4, 7, 5], ![0, 13, 11, 4, 8, 7], ![0, 13, 11, 15, 14, 7], ![0, 13, 11, 15, 8, 7], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 10, 11, 4, 5]], [
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨51948, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩], ⟨123924, 0⟩⟩, [0, 1, 2, 3, 8, 9, 10], [4, 5, 6, 7, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨3960, 0⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨3960, 0⟩⟩, [2, 9], [3, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 26316⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [5, 8, 9, 10, 17], [6, 7, 11, 12, 13, 14, 15, 16, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5856⟩⟩, [6, 11, 12, 15, 18], [7, 13, 14, 16, 19]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨52, 0⟩, ⟨26, 0⟩, ⟨36, 0⟩], ⟨112212, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨28, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨41940, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 56⟩, ⟨11, 0⟩, ⟨0, 39⟩], ⟨0, 83880⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨42, 0⟩], ⟨78108, 0⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 6, 6, 6, 6, 6, 6, 1, 1, 1], [4, 6, 6, 6, 6, 6, 6, 1, 1, 1], [6, 6, 6, 6, 6, 6, 1, 1, 1], [8, 7, 7, 9, 9, 10, 10, 10], [7, 7, 9, 9, 10, 10, 10], [11, 12, 12, 10, 10, 10], [12, 12, 10, 10, 10], [7, 10, 10, 10], [10, 10, 10], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0047 w150MassD6Chunk0047_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722716428517434037901374103446678751871895451492193819667191066086451053144842436608⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_misc : w150D6Packet0040Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_vertices01 : sliceAll w150D6Packet0040Packet.geometry.vertices (fastVertexTest w150D6Packet0040Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_vertices02 : sliceAll w150D6Packet0040Packet.geometry.vertices (fastVertexTest w150D6Packet0040Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_vertices03 : sliceAll w150D6Packet0040Packet.geometry.vertices (fastVertexTest w150D6Packet0040Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_vertices04 : sliceAll w150D6Packet0040Packet.geometry.vertices (fastVertexTest w150D6Packet0040Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_vertices_all : sliceLedger w150D6Packet0040Packet.geometry.vertices (fastVertexTest w150D6Packet0040Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0040_vertices01, w150D6Packet0040_vertices02, w150D6Packet0040_vertices03, w150D6Packet0040_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_vertices_all_standard : sliceLedger w150D6Packet0040Packet.geometry.vertices (w150D6Packet0040Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0040_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_planes01 : sliceAll w150D6Packet0040Packet.geometry.planes (fun G => G.check w150D6Packet0040Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_planes02 : sliceAll w150D6Packet0040Packet.geometry.planes (fun G => G.check w150D6Packet0040Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_planes03 : sliceAll w150D6Packet0040Packet.geometry.planes (fun G => G.check w150D6Packet0040Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_planes04 : sliceAll w150D6Packet0040Packet.geometry.planes (fun G => G.check w150D6Packet0040Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_planes05 : sliceAll w150D6Packet0040Packet.geometry.planes (fun G => G.check w150D6Packet0040Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_planes_all : sliceLedger w150D6Packet0040Packet.geometry.planes (fun G => G.check w150D6Packet0040Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0040_planes01, w150D6Packet0040_planes02, w150D6Packet0040_planes03, w150D6Packet0040_planes04, w150D6Packet0040_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_pairs01 : sliceAll (List.range w150D6Packet0040Packet.geometry.faces.length) w150D6Packet0040Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_pairs02 : sliceAll (List.range w150D6Packet0040Packet.geometry.faces.length) w150D6Packet0040Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_pairs03 : sliceAll (List.range w150D6Packet0040Packet.geometry.faces.length) w150D6Packet0040Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_pairs04 : sliceAll (List.range w150D6Packet0040Packet.geometry.faces.length) w150D6Packet0040Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_pairs05 : sliceAll (List.range w150D6Packet0040Packet.geometry.faces.length) w150D6Packet0040Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_pairs_all : sliceLedger (List.range w150D6Packet0040Packet.geometry.faces.length) w150D6Packet0040Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0040_pairs01, w150D6Packet0040_pairs02, w150D6Packet0040_pairs03, w150D6Packet0040_pairs04, w150D6Packet0040_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_volumes01 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_volumes02 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_volumes03 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_volumes04 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_volumes05 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_volumes06 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_volumes07 : sliceAll (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_volumes_all : sliceLedger (List.finRange w150D6Packet0040Packet.masses.length) (w150D6Packet0040Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0040_volumes01, w150D6Packet0040_volumes02, w150D6Packet0040_volumes03, w150D6Packet0040_volumes04, w150D6Packet0040_volumes05, w150D6Packet0040_volumes06, w150D6Packet0040_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0040 : List (ChamberPacket 5) := [w150D6Packet0040Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_checked : w150D6Packet0040.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0040_misc w150D6Packet0040_vertices_all_standard w150D6Packet0040_planes_all w150D6Packet0040_pairs_all w150D6Packet0040_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0040_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0040) 32651735040000000000000 2019532800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0041Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11268, 12324, 13360, 13436, 13976, 14836], 22⟩, [⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 3, 6], ![0, 1, 8, 7, 3, 6], ![0, 1, 8, 9, 3, 6], ![0, 1, 8, 9, 10, 6], ![0, 1, 9, 11, 4, 5], ![0, 1, 9, 11, 12, 5], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 3, 5, 6], ![0, 1, 9, 12, 5, 6], ![0, 1, 9, 12, 10, 6], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 5, 6], ![0, 13, 2, 7, 3, 6], ![0, 13, 14, 2, 3, 4], ![0, 13, 14, 2, 7, 3], ![0, 13, 14, 15, 3, 4], ![0, 16, 1, 2, 3, 4], ![0, 16, 1, 2, 7, 3], ![0, 16, 1, 9, 11, 4], ![0, 16, 1, 9, 3, 4], ![0, 16, 1, 8, 7, 3], ![0, 16, 1, 8, 9, 3], ![0, 16, 14, 2, 3, 4], ![0, 16, 14, 2, 7, 3], ![0, 16, 14, 15, 3, 4], ![0, 16, 17, 9, 11, 4], ![0, 16, 17, 9, 3, 4], ![0, 16, 17, 15, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 3960⟩⟩, [0, 12, 15, 18, 24], [1, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 91⟩, ⟨0, 9⟩, ⟨0, 95⟩, ⟨0, 90⟩], ⟨0, 171720⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨129, 0⟩, ⟨136, 0⟩, ⟨133, 0⟩, ⟨133, 0⟩, ⟨126, 0⟩], ⟨384372, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩, ⟨18, 0⟩], ⟨47736, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 18⟩], ⟨0, 54432⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 6⟩], ⟨0, 12600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩], ⟨47736, 0⟩⟩, [4, 6, 8, 9], [5, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 156⟩, ⟨0, 247⟩, ⟨0, 169⟩, ⟨0, 247⟩, ⟨0, 252⟩], ⟨0, 632448⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 3⟩], ⟨0, 1980⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨95, 0⟩, ⟨147, 0⟩, ⟨13, 0⟩, ⟨78, 0⟩], ⟨230760, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨52, 0⟩, ⟨26, 0⟩, ⟨36, 0⟩], ⟨112212, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨50220, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨54180, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨6192, 0⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [18, 19, 22, 24, 25, 26], [20, 21, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨42, 0⟩, ⟨44, 0⟩, ⟨40, 0⟩], ⟨123924, 0⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 22⟩, ⟨0, 20⟩], ⟨0, 61404⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 14⟩, ⟨0, 1⟩, ⟨0, 6⟩], ⟨0, 20412⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 39⟩, ⟨0, 29⟩], ⟨0, 78108⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨28, 0⟩, ⟨2, 0⟩, ⟨12, 0⟩], ⟨41940, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 118932⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 38⟩], ⟨0, 116952⟩⟩, [27, 28], [29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [0, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [0, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19], [16, 16, 17, 17, 18, 18, 18, 19, 19, 19], [20, 21, 21, 18, 18, 18, 19, 19, 19], [21, 21, 18, 18, 18, 19, 19, 19], [16, 18, 18, 18, 19, 19, 19], [18, 18, 18, 19, 19, 19], [0, 15, 16, 16, 16], [15, 16, 16, 16], [16, 16, 16], [22, 23], [23], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722716428517434037901374116000882222645256979163772666082523898291152934873656721408⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_misc : w150D6Packet0041Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_vertices01 : sliceAll w150D6Packet0041Packet.geometry.vertices (fastVertexTest w150D6Packet0041Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_vertices02 : sliceAll w150D6Packet0041Packet.geometry.vertices (fastVertexTest w150D6Packet0041Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_vertices03 : sliceAll w150D6Packet0041Packet.geometry.vertices (fastVertexTest w150D6Packet0041Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_vertices04 : sliceAll w150D6Packet0041Packet.geometry.vertices (fastVertexTest w150D6Packet0041Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_vertices05 : sliceAll w150D6Packet0041Packet.geometry.vertices (fastVertexTest w150D6Packet0041Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_vertices_all : sliceLedger w150D6Packet0041Packet.geometry.vertices (fastVertexTest w150D6Packet0041Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0041_vertices01, w150D6Packet0041_vertices02, w150D6Packet0041_vertices03, w150D6Packet0041_vertices04, w150D6Packet0041_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_vertices_all_standard : sliceLedger w150D6Packet0041Packet.geometry.vertices (w150D6Packet0041Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0041_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_planes01 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_planes02 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_planes03 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_planes04 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_planes05 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_planes06 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_planes07 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_planes08 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_planes_all : sliceLedger w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0041_planes01, w150D6Packet0041_planes02, w150D6Packet0041_planes03, w150D6Packet0041_planes04, w150D6Packet0041_planes05, w150D6Packet0041_planes06, w150D6Packet0041_planes07, w150D6Packet0041_planes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_pairs01 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_pairs02 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_pairs03 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_pairs04 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_pairs05 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_pairs06 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_pairs07 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_pairs08 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_pairs_all : sliceLedger (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0041_pairs01, w150D6Packet0041_pairs02, w150D6Packet0041_pairs03, w150D6Packet0041_pairs04, w150D6Packet0041_pairs05, w150D6Packet0041_pairs06, w150D6Packet0041_pairs07, w150D6Packet0041_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_volumes01 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_volumes02 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_volumes03 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_volumes04 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_volumes05 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_volumes06 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_volumes07 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_volumes08 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_volumes09 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_volumes10 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_volumes_all : sliceLedger (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0041_volumes01, w150D6Packet0041_volumes02, w150D6Packet0041_volumes03, w150D6Packet0041_volumes04, w150D6Packet0041_volumes05, w150D6Packet0041_volumes06, w150D6Packet0041_volumes07, w150D6Packet0041_volumes08, w150D6Packet0041_volumes09, w150D6Packet0041_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0041 : List (ChamberPacket 5) := [w150D6Packet0041Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_checked : w150D6Packet0041.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0041_misc w150D6Packet0041_vertices_all_standard w150D6Packet0041_planes_all w150D6Packet0041_pairs_all w150D6Packet0041_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0041_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0041) 32651735040000000000000 23214720000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0042Packet : ChamberPacket 5 :=
  ⟨⟨⟨![14586, 15398, 16798, 17253, 17885, 18880], 28⟩, [⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 1, 8, 9, 3, 6], ![0, 1, 8, 9, 10, 6], ![0, 1, 8, 11, 7, 6], ![0, 1, 8, 11, 10, 6], ![0, 1, 12, 7, 6, 5], ![0, 1, 12, 11, 7, 6], ![0, 1, 12, 11, 10, 6], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 6, 5], ![0, 13, 14, 15, 4, 5], ![0, 13, 14, 15, 16, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 17, 16, 5], ![0, 13, 14, 17, 6, 5], ![0, 13, 18, 7, 6, 5], ![0, 13, 18, 17, 16, 5], ![0, 13, 18, 17, 6, 5], ![0, 19, 18, 7, 6, 5], ![0, 19, 18, 17, 16, 5], ![0, 19, 18, 17, 6, 5], ![0, 19, 20, 18, 7, 6], ![0, 19, 20, 18, 17, 6], ![0, 19, 20, 11, 7, 6], ![0, 19, 20, 11, 10, 6], ![0, 19, 20, 21, 17, 6], ![0, 19, 20, 21, 10, 6], ![0, 19, 12, 7, 6, 5], ![0, 19, 12, 11, 7, 6], ![0, 19, 12, 11, 10, 6], ![0, 22, 13, 2, 3, 6], ![0, 22, 13, 2, 7, 6], ![0, 22, 13, 18, 7, 6], ![0, 22, 13, 18, 17, 6], ![0, 22, 13, 14, 3, 6], ![0, 22, 13, 14, 17, 6], ![0, 22, 8, 2, 3, 6], ![0, 22, 8, 2, 7, 6], ![0, 22, 8, 9, 3, 6], ![0, 22, 8, 9, 10, 6], ![0, 22, 8, 11, 7, 6], ![0, 22, 8, 11, 10, 6], ![0, 22, 23, 14, 3, 6], ![0, 22, 23, 14, 17, 6], ![0, 22, 23, 9, 3, 6], ![0, 22, 23, 9, 10, 6], ![0, 22, 23, 21, 17, 6], ![0, 22, 23, 21, 10, 6], ![0, 22, 20, 18, 7, 6], ![0, 22, 20, 18, 17, 6], ![0, 22, 20, 11, 7, 6], ![0, 22, 20, 11, 10, 6], ![0, 22, 20, 21, 17, 6], ![0, 22, 20, 21, 10, 6]], [
      ⟨⟨![⟨0, 26⟩, ⟨0, 39⟩, ⟨0, 26⟩, ⟨0, 41⟩, ⟨0, 40⟩], ⟨0, 101508⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 39⟩, ⟨0, 26⟩, ⟨0, 39⟩, ⟨0, 42⟩], ⟨0, 101508⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨18540, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 36, 37, 38, 39, 40, 41, 42, 43, 44, 48, 49, 50], [6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 45, 46, 47, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 10572⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 22284⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 39⟩, ⟨0, 43⟩], ⟨0, 120048⟩⟩, [3, 36, 42], [4, 37, 43]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨20520, 0⟩⟩, [3, 4, 42, 43], [5, 6, 44, 45]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 44⟩, ⟨0, 43⟩, ⟨0, 42⟩, ⟨0, 43⟩], ⟨0, 125724⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 44⟩, ⟨0, 43⟩, ⟨0, 42⟩, ⟨0, 46⟩], ⟨0, 127704⟩⟩, [5, 6, 44, 45], [7, 8, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 45⟩, ⟨0, 37⟩], ⟨0, 73800⟩⟩, [7, 10, 29, 34, 46, 56], [8, 11, 30, 35, 47, 57]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 45⟩, ⟨0, 43⟩], ⟨0, 77760⟩⟩, [9, 33], [10, 11, 34, 35]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 40⟩, ⟨0, 28⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 104424⟩⟩, [12, 17], [13, 18]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 40⟩, ⟨0, 28⟩, ⟨0, 39⟩, ⟨0, 43⟩], ⟨0, 104424⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 6108⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 10⟩, ⟨0, 12⟩, ⟨0, 13⟩], ⟨0, 33540⟩⟩, [12, 13, 14], [21, 22, 23]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨15624, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9912⟩⟩, [15, 17, 18, 40, 48, 50, 51], [16, 19, 20, 41, 49, 52, 53]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨12, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨12216, 0⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 18⟩, ⟨0, 12⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 47256⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 10⟩], ⟨0, 23628⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨4, 0⟩, ⟨52, 0⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 11304⟩⟩, [19, 22], [20, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 52⟩, ⟨33, 0⟩, ⟨49, 0⟩], ⟨11304, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨74, 0⟩, ⟨0, 0⟩, ⟨111, 0⟩, ⟨127, 0⟩], ⟨210360, 0⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 68280⟩⟩, [24, 25, 26], [27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4740⟩⟩, [24, 25, 26], [33, 34, 35]⟩,
      ⟨⟨![⟨40, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨115152, 0⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 74⟩, ⟨0, 0⟩, ⟨0, 119⟩, ⟨0, 119⟩], ⟨0, 210360⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨33, 0⟩, ⟨49, 0⟩], ⟨73800, 0⟩⟩, [27, 38, 54], [28, 39, 55]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 63⟩, ⟨0, 55⟩], ⟨0, 106200⟩⟩, [27, 28, 54, 55], [29, 30, 56, 57]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 31⟩], ⟨0, 63000⟩⟩, [27, 28, 54, 55], [31, 32, 58, 59]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 48300⟩⟩, [27, 28, 29, 30, 31, 32], [33, 34, 35]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨55, 0⟩], ⟨84600, 0⟩⟩, [29, 30, 56, 57], [31, 32, 58, 59]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [31, 52, 58], [32, 53, 59]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 53⟩, ⟨0, 53⟩, ⟨0, 48⟩, ⟨0, 52⟩], ⟨0, 149784⟩⟩, [36, 37], [38, 39]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨0, 8808⟩⟩, [36, 37], [40, 41]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨5, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨27288, 0⟩⟩, [36, 37, 38, 39, 40, 41], [42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨18264, 0⟩⟩, [36, 37, 38, 39, 40, 41], [48, 49, 50, 51, 52, 53]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨36, 0⟩, ⟨40, 0⟩], ⟨110136, 0⟩⟩, [38, 39], [40, 41]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨0, 11064⟩⟩, [42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 56⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 157440⟩⟩, [42, 43, 44, 45, 46, 47], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2256, 0⟩⟩, [48, 49], [50, 51]⟩,
      ⟨⟨![⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 43⟩], ⟨0, 117792⟩⟩, [48, 49, 50, 51, 52, 53], [54, 55, 56, 57, 58, 59]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 10, 10, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [15, 15, 15, 15, 15, 15, 16, 16, 16, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [18, 19, 19, 20, 20, 21, 21, 21, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [19, 19, 20, 20, 21, 21, 21, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [13, 18, 18, 21, 21, 21, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [18, 18, 21, 21, 21, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [22, 21, 21, 21, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [21, 21, 21, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [23, 23, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [22, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [24, 24, 25, 25, 25, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [28, 25, 25, 25, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [25, 25, 25, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [29, 30, 30, 31, 31, 32, 32, 32, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [30, 30, 31, 31, 32, 32, 32, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [11, 33, 33, 32, 32, 32, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [33, 33, 32, 32, 32, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [34, 32, 32, 32, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [32, 32, 32, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [12, 12, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [11, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [7, 35, 35, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 3, 3, 3, 3, 3, 3], [35, 35, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 3, 3, 3, 3, 3, 3], [29, 39, 39, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 3, 3, 3, 3, 3, 3], [39, 39, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 3, 3, 3, 3, 3, 3], [18, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 3, 3, 3, 3, 3, 3], [37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 3, 3, 3, 3, 3, 3], [7, 8, 8, 3, 3, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41], [8, 8, 3, 3, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41], [3, 10, 10, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41], [10, 10, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41], [11, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41], [40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41], [18, 42, 42, 3, 3, 43, 43, 43, 43, 43, 43], [42, 42, 3, 3, 43, 43, 43, 43, 43, 43], [3, 18, 18, 43, 43, 43, 43, 43, 43], [18, 18, 43, 43, 43, 43, 43, 43], [34, 43, 43, 43, 43, 43, 43], [43, 43, 43, 43, 43, 43], [29, 30, 30, 31, 31], [30, 30, 31, 31], [11, 33, 33], [33, 33], [34], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0052 w150MassD6Chunk0052_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0052 w150MassD6Chunk0052_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0052 w150MassD6Chunk0052_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0052 w150MassD6Chunk0052_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0052 w150MassD6Chunk0052_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0052 w150MassD6Chunk0052_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0052 w150MassD6Chunk0052_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0052 w150MassD6Chunk0052_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0052 w150MassD6Chunk0052_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0052 w150MassD6Chunk0052_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0052 w150MassD6Chunk0052_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0053 w150MassD6Chunk0053_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0053 w150MassD6Chunk0053_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0053 w150MassD6Chunk0053_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0053 w150MassD6Chunk0053_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0053 w150MassD6Chunk0053_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0053 w150MassD6Chunk0053_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0053 w150MassD6Chunk0053_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0053 w150MassD6Chunk0053_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0053 w150MassD6Chunk0053_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0053 w150MassD6Chunk0053_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0053 w150MassD6Chunk0053_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0054 w150MassD6Chunk0054_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0054 w150MassD6Chunk0054_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0054 w150MassD6Chunk0054_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0054 w150MassD6Chunk0054_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0054 w150MassD6Chunk0054_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0054 w150MassD6Chunk0054_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0054 w150MassD6Chunk0054_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0054 w150MassD6Chunk0054_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0054 w150MassD6Chunk0054_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0054 w150MassD6Chunk0054_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0054 w150MassD6Chunk0054_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0055 w150MassD6Chunk0055_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0055 w150MassD6Chunk0055_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0055 w150MassD6Chunk0055_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0055 w150MassD6Chunk0055_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0055 w150MassD6Chunk0055_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0055 w150MassD6Chunk0055_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0055 w150MassD6Chunk0055_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0055 w150MassD6Chunk0055_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0055 w150MassD6Chunk0055_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0055 w150MassD6Chunk0055_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0055 w150MassD6Chunk0055_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722716428517434037901374116000882225568260253825578502489854878097491306051931209728⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0043Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9576, 9636, 10572, 11223, 11661, 12132], 18⟩, [⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 558, 625, 625, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 4, 5, 7], ![0, 1, 8, 9, 5, 7], ![0, 1, 8, 9, 10, 7], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 3, 6, 5], ![0, 1, 11, 8, 4, 5], ![0, 1, 11, 8, 9, 5], ![0, 1, 11, 12, 6, 5], ![0, 1, 11, 12, 9, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 4, 5, 7], ![0, 13, 14, 2, 6, 5], ![0, 13, 14, 2, 5, 7], ![0, 13, 14, 15, 2, 7], ![0, 16, 17, 1, 2, 7], ![0, 16, 17, 1, 10, 7], ![0, 16, 17, 15, 2, 7], ![0, 16, 14, 2, 6, 5], ![0, 16, 14, 2, 5, 7], ![0, 16, 14, 15, 2, 7], ![0, 16, 1, 2, 6, 5], ![0, 16, 1, 2, 5, 7], ![0, 16, 1, 12, 6, 5], ![0, 16, 1, 12, 9, 5], ![0, 16, 1, 9, 5, 7], ![0, 16, 1, 9, 10, 7]], [
      ⟨⟨![⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [0, 6, 12], [1, 7, 13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨44880, 0⟩⟩, [0, 1, 24], [2, 25]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [0, 1, 2, 6, 7, 10, 18, 24, 25, 26], [3, 4, 5, 8, 9, 11, 19, 27, 28, 29]⟩,
      ⟨⟨![⟨27, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨91752, 0⟩⟩, [0, 1, 2, 24, 25], [6, 7, 8, 9, 10, 11, 26, 27]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19], [12, 13, 14, 15, 16, 17, 20]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨22440, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨36, 0⟩, ⟨24, 0⟩, ⟨35, 0⟩, ⟨39, 0⟩], ⟨92712, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨15624, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨36, 0⟩, ⟨24, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨92712, 0⟩⟩, [4, 28], [5, 29]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨37, 0⟩, ⟨41, 0⟩], ⟨114192, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨39, 0⟩], ⟨108336, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨38064, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [12, 13, 15, 21], [14, 16, 22]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨0, 45756⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨33, 0⟩, ⟨33, 0⟩, ⟨33, 0⟩, ⟨37, 0⟩], ⟨99132, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [15, 16, 21, 22], [17, 23]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 99132⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 22440⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [26, 27], [28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 2, 2, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [2, 4, 16, 16, 16, 17, 17, 17, 17, 17, 17], [4, 16, 16, 16, 17, 17, 17, 17, 17, 17], [16, 16, 16, 17, 17, 17, 17, 17, 17], [12, 15, 18, 18, 18, 18, 18, 18], [15, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18], [1, 3, 3, 2, 2], [3, 3, 2, 2], [2, 19, 19], [19, 19], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722716428517434037901374116000882225567546629979225522707782060141295233670827737088⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_misc : w150D6Packet0043Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_vertices01 : sliceAll w150D6Packet0043Packet.geometry.vertices (fastVertexTest w150D6Packet0043Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_vertices02 : sliceAll w150D6Packet0043Packet.geometry.vertices (fastVertexTest w150D6Packet0043Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_vertices03 : sliceAll w150D6Packet0043Packet.geometry.vertices (fastVertexTest w150D6Packet0043Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_vertices04 : sliceAll w150D6Packet0043Packet.geometry.vertices (fastVertexTest w150D6Packet0043Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_vertices05 : sliceAll w150D6Packet0043Packet.geometry.vertices (fastVertexTest w150D6Packet0043Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_vertices_all : sliceLedger w150D6Packet0043Packet.geometry.vertices (fastVertexTest w150D6Packet0043Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0043_vertices01, w150D6Packet0043_vertices02, w150D6Packet0043_vertices03, w150D6Packet0043_vertices04, w150D6Packet0043_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_vertices_all_standard : sliceLedger w150D6Packet0043Packet.geometry.vertices (w150D6Packet0043Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0043_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_planes01 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_planes02 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_planes03 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_planes04 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_planes05 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_planes06 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_planes07 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_planes_all : sliceLedger w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0043_planes01, w150D6Packet0043_planes02, w150D6Packet0043_planes03, w150D6Packet0043_planes04, w150D6Packet0043_planes05, w150D6Packet0043_planes06, w150D6Packet0043_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_pairs01 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_pairs02 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_pairs03 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_pairs04 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_pairs05 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_pairs06 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_pairs07 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_pairs08 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_pairs_all : sliceLedger (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0043_pairs01, w150D6Packet0043_pairs02, w150D6Packet0043_pairs03, w150D6Packet0043_pairs04, w150D6Packet0043_pairs05, w150D6Packet0043_pairs06, w150D6Packet0043_pairs07, w150D6Packet0043_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_volumes01 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_volumes02 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_volumes03 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_volumes04 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_volumes05 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_volumes06 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_volumes07 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_volumes08 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_volumes09 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_volumes10 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_volumes_all : sliceLedger (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0043_volumes01, w150D6Packet0043_volumes02, w150D6Packet0043_volumes03, w150D6Packet0043_volumes04, w150D6Packet0043_volumes05, w150D6Packet0043_volumes06, w150D6Packet0043_volumes07, w150D6Packet0043_volumes08, w150D6Packet0043_volumes09, w150D6Packet0043_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0043 : List (ChamberPacket 5) := [w150D6Packet0043Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_checked : w150D6Packet0043.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0043_misc w150D6Packet0043_vertices_all_standard w150D6Packet0043_planes_all w150D6Packet0043_pairs_all w150D6Packet0043_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0043_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0043) 32651735040000000000000 14540659200 = true := by decide +kernel

end Goldbach.DS7.Finite

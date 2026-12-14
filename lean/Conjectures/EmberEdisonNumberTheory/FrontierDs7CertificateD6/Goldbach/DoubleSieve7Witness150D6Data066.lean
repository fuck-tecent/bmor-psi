import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data031

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data066 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0259Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9718, 10754, 11986, 12650, 13324, 13568], 20⟩, [⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 3, 4, 5], ![0, 9, 10, 11, 2, 3], ![0, 9, 10, 11, 12, 3], ![0, 9, 10, 13, 11, 12], ![0, 9, 14, 1, 2, 3], ![0, 9, 14, 1, 8, 3], ![0, 9, 14, 11, 2, 3], ![0, 9, 14, 11, 12, 3], ![0, 9, 14, 15, 8, 3], ![0, 9, 14, 15, 12, 3], ![0, 9, 16, 14, 11, 12], ![0, 9, 16, 14, 15, 12], ![0, 9, 16, 13, 11, 12], ![0, 17, 1, 2, 3, 5], ![0, 17, 1, 2, 5, 7], ![0, 17, 1, 8, 3, 5], ![0, 17, 9, 1, 2, 3], ![0, 17, 9, 1, 8, 3], ![0, 17, 9, 10, 2, 3], ![0, 18, 1, 2, 6, 7], ![0, 18, 9, 14, 1, 2], ![0, 18, 9, 14, 11, 2], ![0, 18, 9, 10, 11, 2], ![0, 18, 9, 10, 13, 11], ![0, 18, 9, 16, 14, 11], ![0, 18, 9, 16, 13, 11], ![0, 18, 17, 1, 2, 7], ![0, 18, 17, 9, 1, 2], ![0, 18, 17, 9, 10, 2], ![0, 18, 17, 19, 16, 13], ![0, 18, 17, 9, 16, 13], ![0, 18, 17, 9, 10, 13]], [
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨45, 0⟩], ⟨85824, 0⟩⟩, [0, 16], [1, 2, 17]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 131580⟩⟩, [0, 1, 2, 16, 17], [3, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 22], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 6060⟩⟩, [0, 1, 2, 3, 22], [16, 17, 18, 19, 20, 21, 29, 30, 31]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 23⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 40284⟩⟩, [0, 1, 2, 3], [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 45⟩], ⟨0, 111564⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 63⟩, ⟨0, 69⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 89760⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨41136, 0⟩⟩, [4, 5, 25], [6, 26]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 41⟩, ⟨0, 45⟩], ⟨0, 128940⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 7428⟩⟩, [4, 5, 6, 25, 26], [13, 14, 15, 27, 28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23, 24, 25, 26, 27, 28], [16, 17, 18, 19, 20, 21, 29, 30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨43632, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 50⟩, ⟨0, 41⟩, ⟨0, 46⟩], ⟨0, 133020⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨30, 0⟩], ⟨67740, 0⟩⟩, [7, 8, 11, 23], [9, 10, 12, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 32640⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨8760, 0⟩⟩, [7, 8, 9, 10, 11, 12, 23, 24], [13, 14, 15, 27, 28]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 1035⟩, ⟨0, 1125⟩, ⟨0, 82⟩, ⟨0, 420⟩], ⟨0, 1604280⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 360⟩, ⟨0, 345⟩, ⟨0, 375⟩, ⟨0, 328⟩, ⟨0, 360⟩], ⟨0, 1031520⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 22⟩, ⟨0, 23⟩], ⟨0, 68184⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩], ⟨68184, 0⟩⟩, [13, 14, 27], [15, 28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 129⟩, ⟨0, 129⟩, ⟨0, 12⟩, ⟨0, 43⟩], ⟨0, 183360⟩⟩, [16, 17, 18, 29], [19, 20, 21, 30, 31]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨18528, 0⟩⟩, [16, 17, 18, 19, 20, 21], [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 123⟩, ⟨0, 92⟩], ⟨0, 211380⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨135, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨123, 0⟩, ⟨92, 0⟩], ⟨211380, 0⟩⟩, [19, 20, 30], [21, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 0⟩], ⟨0, 80568⟩⟩, [22], [32, 33, 34]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨41, 0⟩, ⟨45, 0⟩], ⟨128940, 0⟩⟩, [23, 24], [25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨43632, 0⟩⟩, [23, 24, 25, 26, 27, 28], [32, 33, 34]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨46, 0⟩], ⟨37056, 0⟩⟩, [29, 30, 31], [32, 33, 34]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 72⟩, ⟨0, 72⟩, ⟨0, 0⟩, ⟨0, 115⟩], ⟨0, 161808⟩⟩, [32], [33, 34]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨69, 0⟩, ⟨0, 46⟩], ⟨39948, 0⟩⟩, [33], [34]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [8, 8, 8, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 13, 13, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 13, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [16, 17, 17, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [17, 17, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [18, 19, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [19, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [0, 1, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [1, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [2, 2, 2, 2, 2, 2, 3, 3, 3, 24, 24, 24], [13, 25, 25, 15, 15, 10, 10, 10, 26, 26, 26], [25, 25, 15, 15, 10, 10, 10, 26, 26, 26], [7, 9, 9, 10, 10, 10, 26, 26, 26], [9, 9, 10, 10, 10, 26, 26, 26], [19, 10, 10, 10, 26, 26, 26], [10, 10, 10, 26, 26, 26], [20, 20, 27, 27, 27], [23, 27, 27, 27], [27, 27, 27], [28, 28], [29], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨9, by decide⟩],
    161390602950985728260060282036149901347981691429725552710329771460647495965319063311476048497662040804716499684695212032⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_misc : w150D6Packet0259Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_vertices01 : sliceAll w150D6Packet0259Packet.geometry.vertices (fastVertexTest w150D6Packet0259Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_vertices02 : sliceAll w150D6Packet0259Packet.geometry.vertices (fastVertexTest w150D6Packet0259Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_vertices03 : sliceAll w150D6Packet0259Packet.geometry.vertices (fastVertexTest w150D6Packet0259Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_vertices04 : sliceAll w150D6Packet0259Packet.geometry.vertices (fastVertexTest w150D6Packet0259Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_vertices05 : sliceAll w150D6Packet0259Packet.geometry.vertices (fastVertexTest w150D6Packet0259Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_vertices_all : sliceLedger w150D6Packet0259Packet.geometry.vertices (fastVertexTest w150D6Packet0259Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0259_vertices01, w150D6Packet0259_vertices02, w150D6Packet0259_vertices03, w150D6Packet0259_vertices04, w150D6Packet0259_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_vertices_all_standard : sliceLedger w150D6Packet0259Packet.geometry.vertices (w150D6Packet0259Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0259_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_planes01 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_planes02 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_planes03 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_planes04 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_planes05 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_planes06 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_planes07 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_planes08 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_planes09 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_planes10 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_planes_all : sliceLedger w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0259_planes01, w150D6Packet0259_planes02, w150D6Packet0259_planes03, w150D6Packet0259_planes04, w150D6Packet0259_planes05, w150D6Packet0259_planes06, w150D6Packet0259_planes07, w150D6Packet0259_planes08, w150D6Packet0259_planes09, w150D6Packet0259_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_pairs01 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_pairs02 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_pairs03 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_pairs04 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_pairs05 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_pairs06 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_pairs07 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_pairs08 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_pairs09 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 32 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_pairs_all : sliceLedger (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0259_pairs01, w150D6Packet0259_pairs02, w150D6Packet0259_pairs03, w150D6Packet0259_pairs04, w150D6Packet0259_pairs05, w150D6Packet0259_pairs06, w150D6Packet0259_pairs07, w150D6Packet0259_pairs08, w150D6Packet0259_pairs09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes01 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes02 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes03 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes04 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes05 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes06 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes07 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes08 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes09 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes10 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes11 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes12 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volumes_all : sliceLedger (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0259_volumes01, w150D6Packet0259_volumes02, w150D6Packet0259_volumes03, w150D6Packet0259_volumes04, w150D6Packet0259_volumes05, w150D6Packet0259_volumes06, w150D6Packet0259_volumes07, w150D6Packet0259_volumes08, w150D6Packet0259_volumes09, w150D6Packet0259_volumes10, w150D6Packet0259_volumes11, w150D6Packet0259_volumes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0259 : List (ChamberPacket 5) := [w150D6Packet0259Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_checked : w150D6Packet0259.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0259_misc w150D6Packet0259_vertices_all_standard w150D6Packet0259_planes_all w150D6Packet0259_pairs_all w150D6Packet0259_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0259_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0259) 32651735040000000000000 81398476800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0260Packet : ChamberPacket 5 :=
  ⟨⟨⟨![14796, 16020, 17724, 18948, 19980, 20532], 30⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 11, 6, 4, 5], ![0, 1, 11, 6, 7, 5], ![0, 1, 11, 9, 4, 5], ![0, 1, 11, 9, 10, 5], ![0, 1, 11, 12, 7, 5], ![0, 1, 11, 12, 10, 5], ![0, 13, 1, 8, 9, 10], ![0, 13, 1, 11, 9, 10], ![0, 13, 1, 11, 12, 10], ![0, 13, 14, 11, 9, 10], ![0, 13, 14, 11, 12, 10], ![0, 13, 14, 15, 9, 10], ![0, 13, 14, 15, 10, 16], ![0, 13, 14, 12, 10, 16], ![0, 13, 14, 12, 17, 16], ![0, 13, 18, 8, 9, 10], ![0, 13, 18, 15, 9, 10], ![0, 13, 18, 15, 10, 16], ![0, 19, 2, 3, 4, 5], ![0, 19, 2, 6, 4, 5], ![0, 19, 2, 6, 7, 5], ![0, 19, 20, 3, 4, 5], ![0, 19, 20, 21, 4, 5], ![0, 19, 20, 21, 22, 5], ![0, 19, 23, 6, 4, 5], ![0, 19, 23, 6, 7, 5], ![0, 19, 23, 21, 4, 5], ![0, 19, 23, 21, 22, 5], ![0, 19, 23, 24, 7, 5], ![0, 19, 23, 24, 22, 5], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 2, 6, 4], ![0, 13, 1, 8, 3, 4], ![0, 13, 1, 8, 9, 4], ![0, 13, 1, 11, 6, 4], ![0, 13, 1, 11, 9, 4], ![0, 13, 18, 8, 3, 4], ![0, 13, 18, 8, 9, 4], ![0, 13, 18, 20, 3, 4], ![0, 13, 18, 20, 21, 4], ![0, 13, 18, 15, 9, 4], ![0, 13, 18, 15, 21, 4], ![0, 13, 19, 2, 3, 4], ![0, 13, 19, 2, 6, 4], ![0, 13, 19, 20, 3, 4], ![0, 13, 19, 20, 21, 4], ![0, 13, 19, 23, 6, 4], ![0, 13, 19, 23, 21, 4], ![0, 13, 14, 11, 6, 4], ![0, 13, 14, 11, 9, 4], ![0, 13, 14, 23, 6, 4], ![0, 13, 14, 23, 21, 4], ![0, 13, 14, 15, 9, 4], ![0, 13, 14, 15, 21, 4], ![0, 25, 8, 3, 4, 5], ![0, 25, 8, 9, 4, 5], ![0, 25, 8, 9, 10, 5], ![0, 25, 18, 8, 9, 10], ![0, 25, 18, 15, 9, 10], ![0, 25, 18, 15, 10, 16], ![0, 25, 18, 8, 3, 4], ![0, 25, 18, 8, 9, 4], ![0, 25, 18, 20, 3, 4], ![0, 25, 18, 20, 21, 4], ![0, 25, 18, 15, 9, 4], ![0, 25, 18, 15, 21, 4], ![0, 25, 20, 3, 4, 5], ![0, 25, 20, 21, 4, 5], ![0, 25, 20, 21, 22, 5], ![0, 25, 26, 18, 20, 21], ![0, 25, 26, 18, 15, 21], ![0, 25, 26, 27, 15, 21], ![0, 28, 13, 19, 23, 21], ![0, 28, 13, 19, 20, 21], ![0, 28, 13, 14, 23, 21], ![0, 28, 13, 14, 15, 21], ![0, 28, 13, 18, 20, 21], ![0, 28, 13, 18, 15, 21], ![0, 28, 26, 18, 20, 21], ![0, 28, 26, 18, 15, 21], ![0, 28, 26, 27, 15, 21], ![0, 28, 29, 14, 23, 21], ![0, 28, 29, 14, 15, 21], ![0, 28, 29, 27, 15, 21]], [
      ⟨⟨![⟨105, 0⟩, ⟨129, 0⟩, ⟨129, 0⟩, ⟨153, 0⟩, ⟨0, 199⟩], ⟨161484, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨3, 0⟩, ⟨7, 0⟩], ⟨0, 2076⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨111, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨143, 0⟩, ⟨0, 37⟩], ⟨79284, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 51⟩, ⟨0, 35⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 131268⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨5, 0⟩], ⟨0, 3396⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 142836⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89]⟩,
      ⟨⟨![⟨105, 0⟩, ⟨153, 0⟩, ⟨105, 0⟩, ⟨153, 0⟩, ⟨0, 199⟩], ⟨161484, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨123, 0⟩, ⟨0, 221⟩, ⟨0, 221⟩, ⟨139, 0⟩, ⟨139, 0⟩], ⟨0, 7068⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨111, 0⟩, ⟨111, 0⟩, ⟨111, 0⟩, ⟨159, 0⟩, ⟨0, 185⟩], ⟨157332, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨123, 0⟩, ⟨0, 213⟩, ⟨0, 229⟩, ⟨139, 0⟩, ⟨139, 0⟩], ⟨0, 7068⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨111, 0⟩, ⟨0, 21⟩, ⟨0, 53⟩, ⟨143, 0⟩, ⟨0, 37⟩], ⟨79284, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨111, 0⟩, ⟨135, 0⟩, ⟨87, 0⟩, ⟨159, 0⟩, ⟨0, 185⟩], ⟨157332, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨51, 0⟩, ⟨0, 35⟩], ⟨21648, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨0, 17796⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 2028⟩⟩, [12, 13, 14, 15, 16], [17, 18, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 63, 64, 65], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 72, 73, 74]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26136⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨51, 0⟩, ⟨0, 35⟩], ⟨21648, 0⟩⟩, [13, 15], [14, 16]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 37⟩, ⟨0, 41⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨0, 17796⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 8568⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨0, 21852⟩⟩, [17, 22], [18, 23]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨8568, 0⟩⟩, [17, 18], [19, 20]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 37⟩, ⟨0, 41⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨0, 34956⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨0, 21852⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨20328, 0⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨2, 0⟩], ⟨0, 2028⟩⟩, [24, 25, 26, 30, 31, 34], [27, 28, 29, 32, 33, 35]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 41⟩, ⟨15, 0⟩], ⟨0, 20940⟩⟩, [24, 25, 26], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 26136⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 56, 57, 78, 79, 80, 87], [58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 81, 82, 83, 88]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨51, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨20328, 0⟩⟩, [25, 30], [26, 31]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 44⟩, ⟨17, 0⟩], ⟨0, 22968⟩⟩, [27], [28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨9480, 0⟩⟩, [27, 28, 29], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 44⟩, ⟨17, 0⟩], ⟨0, 22968⟩⟩, [28, 32], [29, 33]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 41⟩, ⟨15, 0⟩], ⟨0, 20940⟩⟩, [30, 31], [34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨9480, 0⟩⟩, [32, 33], [34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 29040⟩⟩, [36, 48], [37, 49]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨51, 0⟩, ⟨68, 0⟩], ⟨89628, 0⟩⟩, [36, 37, 40, 54], [38, 39, 41, 55]⟩,
      ⟨⟨![⟨533, 0⟩, ⟨0, 68⟩, ⟨0, 96⟩, ⟨697, 0⟩, ⟨0, 68⟩], ⟨566676, 0⟩⟩, [36, 37], [40, 41]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 51⟩, ⟨0, 39⟩, ⟨0, 51⟩, ⟨0, 17⟩], ⟨0, 112884⟩⟩, [36, 37, 38, 39, 40, 41, 48, 49, 52, 54, 55, 56], [42, 43, 44, 45, 46, 47, 50, 51, 53, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 34⟩, ⟨0, 22⟩, ⟨0, 51⟩, ⟨0, 34⟩], ⟨0, 105132⟩⟩, [36, 37, 38, 39, 40, 41, 54, 55], [48, 49, 50, 51, 52, 53, 56, 57]⟩,
      ⟨⟨![⟨0, 455⟩, ⟨0, 663⟩, ⟨0, 455⟩, ⟨0, 595⟩, ⟨0, 663⟩], ⟨0, 1661604⟩⟩, [36, 37, 38, 39, 40, 41], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨9192, 0⟩⟩, [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59], [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45108⟩⟩, [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59], [78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89]⟩,
      ⟨⟨![⟨572, 0⟩, ⟨0, 17⟩, ⟨0, 159⟩, ⟨748, 0⟩, ⟨748, 0⟩], ⟨1149984, 0⟩⟩, [38, 42], [39, 43]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 51⟩, ⟨39, 0⟩, ⟨51, 0⟩, ⟨0, 680⟩], ⟨0, 404052⟩⟩, [38, 39], [40, 41]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 17⟩, ⟨0, 5⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 97380⟩⟩, [42, 43, 46, 58], [44, 45, 47, 59]⟩,
      ⟨⟨![⟨0, 533⟩, ⟨0, 765⟩, ⟨0, 533⟩, ⟨0, 697⟩, ⟨0, 697⟩], ⟨0, 1887372⟩⟩, [42, 43], [46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨34, 0⟩, ⟨0, 221⟩], ⟨0, 97056⟩⟩, [42, 43, 44, 45, 46, 47], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 286⟩, ⟨0, 391⟩, ⟨0, 269⟩, ⟨0, 374⟩, ⟨0, 374⟩], ⟨0, 992376⟩⟩, [44, 50], [45, 51]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 255⟩, ⟨0, 229⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨0, 213336⟩⟩, [44, 45], [46, 47]⟩,
      ⟨⟨![⟨0, 533⟩, ⟨0, 731⟩, ⟨0, 499⟩, ⟨0, 697⟩, ⟨0, 731⟩], ⟨0, 1871868⟩⟩, [48, 49], [52, 53]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨0, 221⟩, ⟨0, 169⟩, ⟨68, 0⟩, ⟨0, 221⟩], ⟨0, 294888⟩⟩, [48, 49, 50, 51, 52, 53], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨17, 0⟩, ⟨43, 0⟩, ⟨34, 0⟩, ⟨0, 238⟩], ⟨0, 89304⟩⟩, [50, 51], [52, 53]⟩,
      ⟨⟨![⟨129, 0⟩, ⟨0, 86⟩, ⟨0, 86⟩, ⟨139, 0⟩, ⟨0, 0⟩], ⟨54588, 0⟩⟩, [60], [61, 62]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [60, 61, 62], [63, 64, 65]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 51⟩, ⟨0, 41⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 103692⟩⟩, [60, 61, 62], [66, 67, 68, 69, 70, 71]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [60, 61, 62], [72, 73, 74]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 22524⟩⟩, [60, 61, 62], [75, 76, 77]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77], [78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89]⟩,
      ⟨⟨![⟨129, 0⟩, ⟨0, 81⟩, ⟨0, 91⟩, ⟨139, 0⟩, ⟨0, 0⟩], ⟨54588, 0⟩⟩, [61], [62]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨0, 14100⟩⟩, [63], [64, 65]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 16944⟩⟩, [63, 64, 65], [66, 67, 68, 69, 70, 71]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [63, 64, 65], [75, 76, 77]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨0, 14100⟩⟩, [64], [65]⟩,
      ⟨⟨![⟨660, 0⟩, ⟨0, 17⟩, ⟨0, 71⟩, ⟨748, 0⟩, ⟨0, 0⟩], ⟨745536, 0⟩⟩, [66], [67]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 17⟩, ⟨0, 11⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 69804⟩⟩, [66, 67, 70], [68, 69, 71]⟩,
      ⟨⟨![⟨0, 615⟩, ⟨0, 765⟩, ⟨0, 615⟩, ⟨0, 697⟩, ⟨0, 0⟩], ⟨0, 1510500⟩⟩, [66, 67], [70, 71]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨16944, 0⟩⟩, [66, 67, 68, 69, 70, 71], [72, 73, 74]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 35916⟩⟩, [66, 67, 68, 69, 70, 71], [75, 76, 77]⟩,
      ⟨⟨![⟨0, 330⟩, ⟨0, 391⟩, ⟨0, 313⟩, ⟨0, 374⟩, ⟨0, 0⟩], ⟨0, 790152⟩⟩, [68], [69]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 255⟩, ⟨0, 225⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨0, 231720⟩⟩, [68, 69], [70, 71]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 3804⟩⟩, [72], [73, 74]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [72, 73, 74], [75, 76, 77]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 22⟩, ⟨0, 0⟩], ⟨0, 7608⟩⟩, [73], [74]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [75, 82, 84], [76, 83, 85]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 34596⟩⟩, [75, 76, 84, 85], [77, 86]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨10560, 0⟩⟩, [78], [79]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 27960⟩⟩, [78, 79], [80, 81]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [78, 79, 80, 81, 82, 83, 87, 88], [84, 85, 86, 89]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 42468⟩⟩, [78, 79, 80, 81, 82, 83], [87, 88, 89]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨11016, 0⟩⟩, [80, 81], [82, 83]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 11016⟩⟩, [84, 85, 86], [87, 88, 89]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 1, 1, 12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [21, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [21, 16, 16, 22, 22, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [16, 16, 22, 22, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [24, 25, 25, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [25, 25, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [26, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [27, 27, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [34, 29, 29, 29, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [29, 29, 29, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [35, 35, 36, 36, 36, 36, 36, 36, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [37, 36, 36, 36, 36, 36, 36, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [36, 36, 36, 36, 36, 36, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [34, 29, 29, 38, 38, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [29, 29, 38, 38, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [37, 39, 39, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [39, 39, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [29, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [40, 41, 41, 42, 42, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [41, 41, 42, 42, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [48, 49, 49, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [49, 49, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [41, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [48, 50, 50, 51, 51, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [50, 50, 51, 51, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [54, 55, 55, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [55, 55, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [50, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [40, 43, 43, 56, 56, 57, 57, 57, 57, 57, 57, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [43, 43, 56, 56, 57, 57, 57, 57, 57, 57, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [54, 58, 58, 57, 57, 57, 57, 57, 57, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [58, 58, 57, 57, 57, 57, 57, 57, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [43, 57, 57, 57, 57, 57, 57, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [57, 57, 57, 57, 57, 57, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [41, 44, 44, 43, 43, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [44, 44, 43, 43, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [43, 32, 32, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [32, 32, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [50, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47], [59, 59, 60, 60, 60, 61, 61, 61, 61, 61, 61, 62, 62, 62, 63, 63, 63, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [65, 60, 60, 60, 61, 61, 61, 61, 61, 61, 62, 62, 62, 63, 63, 63, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [60, 60, 60, 61, 61, 61, 61, 61, 61, 62, 62, 62, 63, 63, 63, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [66, 66, 67, 67, 67, 67, 67, 67, 17, 17, 17, 68, 68, 68, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [69, 67, 67, 67, 67, 67, 67, 17, 17, 17, 68, 68, 68, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [67, 67, 67, 67, 67, 67, 17, 17, 17, 68, 68, 68, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [70, 71, 71, 72, 72, 73, 73, 73, 74, 74, 74, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [71, 71, 72, 72, 73, 73, 73, 74, 74, 74, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [75, 76, 76, 73, 73, 73, 74, 74, 74, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [76, 76, 73, 73, 73, 74, 74, 74, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [71, 73, 73, 73, 74, 74, 74, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [73, 73, 73, 74, 74, 74, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [77, 77, 78, 78, 78, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [79, 78, 78, 78, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [78, 78, 78, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [80, 81, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [81, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64], [82, 83, 83, 32, 32, 84, 84, 84, 85, 85, 85], [83, 83, 32, 32, 84, 84, 84, 85, 85, 85], [32, 86, 86, 84, 84, 84, 85, 85, 85], [86, 86, 84, 84, 84, 85, 85, 85], [80, 84, 84, 84, 85, 85, 85], [84, 84, 84, 85, 85, 85], [80, 81, 87, 87, 87], [81, 87, 87, 87], [87, 87, 87], [32, 84], [84], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0410 w150MassD6Chunk0410_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0410 w150MassD6Chunk0410_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0410 w150MassD6Chunk0410_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0410 w150MassD6Chunk0410_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0410 w150MassD6Chunk0410_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0410 w150MassD6Chunk0410_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0410 w150MassD6Chunk0410_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0410 w150MassD6Chunk0410_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0410 w150MassD6Chunk0410_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0410 w150MassD6Chunk0410_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0410 w150MassD6Chunk0410_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0411 w150MassD6Chunk0411_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0411 w150MassD6Chunk0411_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0411 w150MassD6Chunk0411_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0411 w150MassD6Chunk0411_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0411 w150MassD6Chunk0411_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0411 w150MassD6Chunk0411_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0411 w150MassD6Chunk0411_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0411 w150MassD6Chunk0411_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0411 w150MassD6Chunk0411_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0411 w150MassD6Chunk0411_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0411 w150MassD6Chunk0411_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0412 w150MassD6Chunk0412_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0412 w150MassD6Chunk0412_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0412 w150MassD6Chunk0412_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0412 w150MassD6Chunk0412_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0412 w150MassD6Chunk0412_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0412 w150MassD6Chunk0412_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0412 w150MassD6Chunk0412_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0412 w150MassD6Chunk0412_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0412 w150MassD6Chunk0412_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0412 w150MassD6Chunk0412_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0412 w150MassD6Chunk0412_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0413 w150MassD6Chunk0413_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0413 w150MassD6Chunk0413_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0413 w150MassD6Chunk0413_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0413 w150MassD6Chunk0413_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0413 w150MassD6Chunk0413_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0413 w150MassD6Chunk0413_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0413 w150MassD6Chunk0413_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0413 w150MassD6Chunk0413_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0413 w150MassD6Chunk0413_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0413 w150MassD6Chunk0413_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0413 w150MassD6Chunk0413_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0414 w150MassD6Chunk0414_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0414 w150MassD6Chunk0414_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0414 w150MassD6Chunk0414_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0414 w150MassD6Chunk0414_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0414 w150MassD6Chunk0414_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0414 w150MassD6Chunk0414_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0414 w150MassD6Chunk0414_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0414 w150MassD6Chunk0414_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0414 w150MassD6Chunk0414_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0414 w150MassD6Chunk0414_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0414 w150MassD6Chunk0414_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0415 w150MassD6Chunk0415_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0415 w150MassD6Chunk0415_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0415 w150MassD6Chunk0415_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0415 w150MassD6Chunk0415_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0415 w150MassD6Chunk0415_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0415 w150MassD6Chunk0415_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0415 w150MassD6Chunk0415_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0415 w150MassD6Chunk0415_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0415 w150MassD6Chunk0415_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0415 w150MassD6Chunk0415_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0415 w150MassD6Chunk0415_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0416 w150MassD6Chunk0416_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0416 w150MassD6Chunk0416_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0416 w150MassD6Chunk0416_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0416 w150MassD6Chunk0416_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0416 w150MassD6Chunk0416_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0416 w150MassD6Chunk0416_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0416 w150MassD6Chunk0416_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0416 w150MassD6Chunk0416_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0416 w150MassD6Chunk0416_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0416 w150MassD6Chunk0416_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0416 w150MassD6Chunk0416_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0417 w150MassD6Chunk0417_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0417 w150MassD6Chunk0417_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0417 w150MassD6Chunk0417_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0417 w150MassD6Chunk0417_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0417 w150MassD6Chunk0417_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0417 w150MassD6Chunk0417_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0417 w150MassD6Chunk0417_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0417 w150MassD6Chunk0417_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0417 w150MassD6Chunk0417_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0417 w150MassD6Chunk0417_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0417 w150MassD6Chunk0417_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901347981691429725552710329771460647498888322337973281884904993020611054870862969700352⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0261Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9060, 9588, 10548, 11400, 11988, 12216], 18⟩, [⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 6, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 4], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 11, 6, 4], ![0, 1, 8, 11, 9, 4], ![0, 1, 12, 7, 6, 4], ![0, 1, 12, 11, 6, 4], ![0, 1, 12, 11, 9, 4], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 4], ![0, 13, 2, 7, 6, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 4], ![0, 13, 14, 15, 4, 5], ![0, 16, 8, 3, 4, 5], ![0, 16, 8, 3, 6, 4], ![0, 16, 8, 9, 4, 5], ![0, 16, 8, 9, 10, 5], ![0, 16, 8, 11, 6, 4], ![0, 16, 8, 11, 9, 4], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 4], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 9, 4, 5], ![0, 16, 17, 9, 10, 5], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [0, 3, 12, 15, 18, 24], [1, 4, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [0, 1, 12, 13], [2, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 11016⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨2028, 0⟩⟩, [0, 1, 2, 3, 4, 18, 19], [7, 8, 9, 10, 11, 22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨6744, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 27, 28], [12, 13, 14, 15, 16, 17, 24, 25, 26, 29]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩], ⟨65640, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 11016⟩⟩, [3, 4, 18, 19], [5, 6, 20, 21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨48396, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 37⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 65556⟩⟩, [5, 20], [6, 21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨37, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨48396, 0⟩⟩, [5, 6, 20, 21], [7, 8, 22, 23]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 35076⟩⟩, [7, 10, 22], [8, 11, 23]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 35076⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨79128, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 35⟩], ⟨0, 19560⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨79128, 0⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨39, 0⟩, ⟨35, 0⟩], ⟨65640, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨6, 0⟩, ⟨0, 35⟩], ⟨0, 19560⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [27], [28]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 6, 6, 3, 3, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 3, 3, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 9, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 1, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [1, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 6, 6, 3, 3, 4, 4, 4, 15, 15, 15], [6, 6, 3, 3, 4, 4, 4, 15, 15, 15], [8, 9, 9, 4, 4, 4, 15, 15, 15], [9, 9, 4, 4, 4, 15, 15, 15], [10, 4, 4, 4, 15, 15, 15], [4, 4, 4, 15, 15, 15], [0, 14, 16, 16, 16], [14, 16, 16, 16], [16, 16, 16], [17, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨8, by decide⟩],
    161390602950985728260060282036149901347981691429725552710329771460647498887608714126928905122920202654858798481866227712⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_misc : w150D6Packet0261Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_vertices01 : sliceAll w150D6Packet0261Packet.geometry.vertices (fastVertexTest w150D6Packet0261Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_vertices02 : sliceAll w150D6Packet0261Packet.geometry.vertices (fastVertexTest w150D6Packet0261Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_vertices03 : sliceAll w150D6Packet0261Packet.geometry.vertices (fastVertexTest w150D6Packet0261Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_vertices04 : sliceAll w150D6Packet0261Packet.geometry.vertices (fastVertexTest w150D6Packet0261Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_vertices05 : sliceAll w150D6Packet0261Packet.geometry.vertices (fastVertexTest w150D6Packet0261Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_vertices_all : sliceLedger w150D6Packet0261Packet.geometry.vertices (fastVertexTest w150D6Packet0261Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0261_vertices01, w150D6Packet0261_vertices02, w150D6Packet0261_vertices03, w150D6Packet0261_vertices04, w150D6Packet0261_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_vertices_all_standard : sliceLedger w150D6Packet0261Packet.geometry.vertices (w150D6Packet0261Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0261_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_planes01 : sliceAll w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_planes02 : sliceAll w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_planes03 : sliceAll w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_planes04 : sliceAll w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_planes05 : sliceAll w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_planes06 : sliceAll w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_planes_all : sliceLedger w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0261_planes01, w150D6Packet0261_planes02, w150D6Packet0261_planes03, w150D6Packet0261_planes04, w150D6Packet0261_planes05, w150D6Packet0261_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_pairs01 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_pairs02 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_pairs03 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_pairs04 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_pairs05 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_pairs06 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_pairs07 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_pairs08 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_pairs_all : sliceLedger (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0261_pairs01, w150D6Packet0261_pairs02, w150D6Packet0261_pairs03, w150D6Packet0261_pairs04, w150D6Packet0261_pairs05, w150D6Packet0261_pairs06, w150D6Packet0261_pairs07, w150D6Packet0261_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_volumes01 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_volumes02 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_volumes03 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_volumes04 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_volumes05 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_volumes06 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_volumes07 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_volumes08 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_volumes09 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_volumes10 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_volumes_all : sliceLedger (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0261_volumes01, w150D6Packet0261_volumes02, w150D6Packet0261_volumes03, w150D6Packet0261_volumes04, w150D6Packet0261_volumes05, w150D6Packet0261_volumes06, w150D6Packet0261_volumes07, w150D6Packet0261_volumes08, w150D6Packet0261_volumes09, w150D6Packet0261_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0261 : List (ChamberPacket 5) := [w150D6Packet0261Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_checked : w150D6Packet0261.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0261_misc w150D6Packet0261_vertices_all_standard w150D6Packet0261_planes_all w150D6Packet0261_pairs_all w150D6Packet0261_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0261_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0261) 32651735040000000000000 66507264000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0262Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8076, 8220, 9708, 9852, 10656, 11088], 16⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 13, 11, 12, 5], ![0, 9, 13, 11, 4, 5], ![0, 9, 13, 6, 4, 5], ![0, 9, 13, 6, 7, 5], ![0, 9, 13, 14, 12, 5], ![0, 9, 13, 14, 7, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 4, 5], ![0, 9, 2, 6, 7, 5], ![0, 15, 8, 2, 6, 7], ![0, 15, 9, 2, 6, 7], ![0, 15, 9, 13, 6, 7], ![0, 15, 9, 13, 14, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 9588⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 16], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 11880⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 35916⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [4, 17], [5, 6, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 19380⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨15, 0⟩], ⟨0, 9480⟩⟩, [4, 5, 6], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1776, 0⟩⟩, [5, 7], [6, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 10800⟩⟩, [7, 8, 11], [9, 10, 12]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 33888⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 64080⟩⟩, [9, 14], [10, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [9, 10, 18], [11, 12, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨13, 0⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [13], [14, 15]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8], [9, 6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8], [6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8], [9, 10, 10, 11, 11, 12, 12, 12, 8, 8, 8, 8], [10, 10, 11, 11, 12, 12, 12, 8, 8, 8, 8], [13, 14, 14, 12, 12, 12, 8, 8, 8, 8], [14, 14, 12, 12, 12, 8, 8, 8, 8], [10, 12, 12, 12, 8, 8, 8, 8], [12, 12, 12, 8, 8, 8, 8], [15, 15, 8, 8, 8, 8], [13, 8, 8, 8, 8], [8, 8, 8, 8], [2, 2, 2], [5, 5], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0422 w150MassD6Chunk0422_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0422 w150MassD6Chunk0422_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0422 w150MassD6Chunk0422_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0422 w150MassD6Chunk0422_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0422 w150MassD6Chunk0422_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0423 w150MassD6Chunk0423_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0423 w150MassD6Chunk0423_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0423 w150MassD6Chunk0423_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0423 w150MassD6Chunk0423_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0423 w150MassD6Chunk0423_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901347981691429725552710329771460647498888366939463678943615974891591141364592575250432⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_misc : w150D6Packet0262Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_vertices01 : sliceAll w150D6Packet0262Packet.geometry.vertices (fastVertexTest w150D6Packet0262Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_vertices02 : sliceAll w150D6Packet0262Packet.geometry.vertices (fastVertexTest w150D6Packet0262Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_vertices03 : sliceAll w150D6Packet0262Packet.geometry.vertices (fastVertexTest w150D6Packet0262Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_vertices04 : sliceAll w150D6Packet0262Packet.geometry.vertices (fastVertexTest w150D6Packet0262Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_vertices_all : sliceLedger w150D6Packet0262Packet.geometry.vertices (fastVertexTest w150D6Packet0262Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0262_vertices01, w150D6Packet0262_vertices02, w150D6Packet0262_vertices03, w150D6Packet0262_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_vertices_all_standard : sliceLedger w150D6Packet0262Packet.geometry.vertices (w150D6Packet0262Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0262_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_planes01 : sliceAll w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_planes02 : sliceAll w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_planes03 : sliceAll w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_planes04 : sliceAll w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_planes05 : sliceAll w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_planes06 : sliceAll w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_planes_all : sliceLedger w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0262_planes01, w150D6Packet0262_planes02, w150D6Packet0262_planes03, w150D6Packet0262_planes04, w150D6Packet0262_planes05, w150D6Packet0262_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_pairs01 : sliceAll (List.range w150D6Packet0262Packet.geometry.faces.length) w150D6Packet0262Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_pairs02 : sliceAll (List.range w150D6Packet0262Packet.geometry.faces.length) w150D6Packet0262Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_pairs03 : sliceAll (List.range w150D6Packet0262Packet.geometry.faces.length) w150D6Packet0262Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_pairs04 : sliceAll (List.range w150D6Packet0262Packet.geometry.faces.length) w150D6Packet0262Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_pairs05 : sliceAll (List.range w150D6Packet0262Packet.geometry.faces.length) w150D6Packet0262Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_pairs_all : sliceLedger (List.range w150D6Packet0262Packet.geometry.faces.length) w150D6Packet0262Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0262_pairs01, w150D6Packet0262_pairs02, w150D6Packet0262_pairs03, w150D6Packet0262_pairs04, w150D6Packet0262_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_volumes01 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_volumes02 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_volumes03 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_volumes04 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_volumes05 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_volumes06 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_volumes07 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_volumes_all : sliceLedger (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0262_volumes01, w150D6Packet0262_volumes02, w150D6Packet0262_volumes03, w150D6Packet0262_volumes04, w150D6Packet0262_volumes05, w150D6Packet0262_volumes06, w150D6Packet0262_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0262 : List (ChamberPacket 5) := [w150D6Packet0262Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_checked : w150D6Packet0262.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0262_misc w150D6Packet0262_vertices_all_standard w150D6Packet0262_planes_all w150D6Packet0262_pairs_all w150D6Packet0262_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0262_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0262) 32651735040000000000000 60970060800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0263 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5508, 5580, 5616, 5688, 6660, 6948], 10⟩, [⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347981691429725552710329771460647498888367113688250158099360867985486803345858363392⟩,
  ⟨⟨⟨![2760, 2912, 3944, 3952, 3968, 4064], 6⟩, [⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901347981691429722101837156363624550307814026397127170976527843123406737036693769027584⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0263_fast : w150D6Packet0263.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0263_checked : w150D6Packet0263.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0263_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0263_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0263) 32651735040000000000000 1750348800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0264Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8536, 8848, 10468, 10500, 11324, 11524], 17⟩, [⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 6, 7, 1, 2, 3], ![0, 6, 7, 8, 1, 3], ![0, 6, 7, 8, 9, 3], ![0, 7, 10, 8, 1, 3], ![0, 7, 10, 8, 9, 3], ![0, 7, 10, 9, 11, 3], ![0, 7, 10, 9, 12, 11], ![0, 7, 10, 8, 9, 12], ![0, 7, 10, 8, 13, 12], ![0, 7, 10, 1, 2, 3], ![0, 7, 10, 14, 2, 3], ![0, 7, 10, 14, 11, 3], ![0, 7, 15, 10, 14, 11], ![0, 7, 15, 10, 13, 12], ![0, 7, 15, 10, 12, 11], ![0, 6, 16, 15, 13, 12], ![0, 6, 7, 8, 9, 12], ![0, 6, 7, 8, 13, 12], ![0, 6, 7, 15, 13, 12]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 6060⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 0⟩], ⟨0, 81684⟩⟩, [0], [17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 129⟩, ⟨0, 129⟩, ⟨0, 12⟩, ⟨0, 43⟩], ⟨0, 183360⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 4080⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨46, 0⟩], ⟨33708, 0⟩⟩, [1, 2, 3, 4, 5, 6], [9, 10, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨135, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨123, 0⟩, ⟨92, 0⟩], ⟨211380, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 123⟩, ⟨123, 0⟩, ⟨92, 0⟩], ⟨67416, 0⟩⟩, [3, 5], [4, 6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 7428⟩⟩, [5, 6, 11], [7, 8, 12, 13]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 41⟩, ⟨0, 45⟩], ⟨0, 128940⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 7428⟩⟩, [5, 6, 7, 8, 9, 10], [14, 15, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨24, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨42516, 0⟩⟩, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19, 20]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨41136, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨24, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨68184, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨69, 0⟩, ⟨0, 69⟩, ⟨46, 0⟩], ⟨33708, 0⟩⟩, [9, 18], [10, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨8760, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩, ⟨41, 0⟩, ⟨30, 0⟩], ⟨17520, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩], ⟨68184, 0⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 24⟩, ⟨0, 46⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 68184⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 72⟩, ⟨0, 69⟩, ⟨0, 0⟩, ⟨0, 115⟩], ⟨0, 158460⟩⟩, [17], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 66⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 69⟩, ⟨46, 0⟩], ⟨0, 43296⟩⟩, [18, 19], [20]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [7, 8, 8, 5, 5, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11], [8, 8, 5, 5, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11], [12, 13, 13, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11], [13, 13, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11], [14, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11], [9, 9, 9, 10, 10, 10, 11, 11, 11, 11], [8, 8, 15, 15, 15, 11, 11, 11, 11], [16, 15, 15, 15, 11, 11, 11, 11], [15, 15, 15, 11, 11, 11, 11], [17, 17, 11, 11, 11, 11], [18, 11, 11, 11, 11], [11, 11, 11, 11], [19, 19, 19], [14, 20], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨2, by decide⟩],
    161390602950985728260060282036149901347981691429722101837156376178753778587387924798749822943175955611438918422583312384⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_misc : w150D6Packet0264Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_vertices01 : sliceAll w150D6Packet0264Packet.geometry.vertices (fastVertexTest w150D6Packet0264Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_vertices02 : sliceAll w150D6Packet0264Packet.geometry.vertices (fastVertexTest w150D6Packet0264Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_vertices03 : sliceAll w150D6Packet0264Packet.geometry.vertices (fastVertexTest w150D6Packet0264Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_vertices04 : sliceAll w150D6Packet0264Packet.geometry.vertices (fastVertexTest w150D6Packet0264Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_vertices05 : sliceAll w150D6Packet0264Packet.geometry.vertices (fastVertexTest w150D6Packet0264Packet witness150Geometry) 16 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_vertices_all : sliceLedger w150D6Packet0264Packet.geometry.vertices (fastVertexTest w150D6Packet0264Packet witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0264_vertices01, w150D6Packet0264_vertices02, w150D6Packet0264_vertices03, w150D6Packet0264_vertices04, w150D6Packet0264_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_vertices_all_standard : sliceLedger w150D6Packet0264Packet.geometry.vertices (w150D6Packet0264Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0264_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_planes01 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_planes02 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_planes03 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_planes04 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_planes05 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_planes06 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_planes07 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_planes_all : sliceLedger w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0264_planes01, w150D6Packet0264_planes02, w150D6Packet0264_planes03, w150D6Packet0264_planes04, w150D6Packet0264_planes05, w150D6Packet0264_planes06, w150D6Packet0264_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_pairs01 : sliceAll (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_pairs02 : sliceAll (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_pairs03 : sliceAll (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_pairs04 : sliceAll (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_pairs05 : sliceAll (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_pairs06 : sliceAll (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 20 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_pairs_all : sliceLedger (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0264_pairs01, w150D6Packet0264_pairs02, w150D6Packet0264_pairs03, w150D6Packet0264_pairs04, w150D6Packet0264_pairs05, w150D6Packet0264_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_volumes01 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_volumes02 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_volumes03 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_volumes04 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_volumes05 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_volumes06 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_volumes07 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_volumes_all : sliceLedger (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0264_volumes01, w150D6Packet0264_volumes02, w150D6Packet0264_volumes03, w150D6Packet0264_volumes04, w150D6Packet0264_volumes05, w150D6Packet0264_volumes06, w150D6Packet0264_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0264 : List (ChamberPacket 5) := [w150D6Packet0264Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_checked : w150D6Packet0264.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0264_misc w150D6Packet0264_vertices_all_standard w150D6Packet0264_planes_all w150D6Packet0264_pairs_all w150D6Packet0264_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0264_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0264) 32651735040000000000000 4906598400 = true := by decide +kernel

end Goldbach.DS7.Finite

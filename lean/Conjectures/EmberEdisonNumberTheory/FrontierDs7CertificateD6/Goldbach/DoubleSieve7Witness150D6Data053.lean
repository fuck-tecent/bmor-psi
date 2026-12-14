import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data024

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data053 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0096Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12626, 13010, 14442, 14640, 15238, 16444], 24⟩, [⟨![472, 472, 660, 660, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![1674, 1674, 1808, 1808, 1808, 2028], 3⟩, ⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 2, 6], ![0, 1, 8, 9, 2, 10], ![0, 1, 9, 2, 3, 4], ![0, 1, 9, 2, 6, 4], ![0, 1, 9, 2, 3, 11], ![0, 1, 9, 2, 10, 11], ![0, 1, 9, 12, 3, 4], ![0, 1, 9, 12, 3, 11], ![0, 13, 14, 15, 1, 8], ![0, 13, 15, 1, 9, 12], ![0, 13, 15, 1, 8, 9], ![0, 13, 15, 16, 9, 12], ![0, 17, 1, 6, 4, 5], ![0, 17, 1, 6, 5, 7], ![0, 17, 1, 9, 6, 4], ![0, 17, 1, 9, 12, 4], ![0, 17, 1, 8, 6, 7], ![0, 17, 1, 8, 9, 6], ![0, 17, 13, 1, 9, 12], ![0, 17, 13, 1, 8, 9], ![0, 17, 13, 14, 1, 8], ![0, 17, 18, 1, 5, 7], ![0, 17, 18, 1, 8, 7], ![0, 17, 18, 14, 1, 8], ![0, 19, 1, 9, 10, 11], ![0, 19, 1, 9, 12, 11], ![0, 19, 1, 8, 9, 10], ![0, 19, 15, 1, 9, 12], ![0, 19, 15, 1, 8, 9], ![0, 19, 15, 16, 9, 12]], [
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 86⟩, ⟨0, 86⟩], ⟨0, 150336⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 1, 2, 16, 17, 25], [3, 4, 5, 20, 21, 26]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 43⟩], ⟨0, 114036⟩⟩, [0, 1, 2, 16, 17], [6, 7, 8, 9, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 45⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 84600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 75168⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 86⟩, ⟨0, 31⟩], ⟨0, 114036⟩⟩, [1, 16], [2, 17]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩], ⟨0, 131580⟩⟩, [3, 20], [4, 5, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 127620⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨10725, 0⟩, ⟨10725, 0⟩, ⟨11739, 0⟩, ⟨8299, 0⟩, ⟨10707, 0⟩], ⟨30416100, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 195⟩, ⟨0, 195⟩, ⟨0, 195⟩, ⟨0, 175⟩, ⟨0, 189⟩], ⟨0, 553020⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 247⟩, ⟨0, 299⟩, ⟨0, 273⟩, ⟨0, 245⟩, ⟨0, 301⟩], ⟨0, 798252⟩⟩, [6, 7, 18], [10, 11, 19]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 10⟩, ⟨0, 20⟩, ⟨0, 13⟩], ⟨0, 42540⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 4620⟩⟩, [8, 9, 28], [10, 11, 29]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 37⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 108756⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 0⟩, ⟨0, 82⟩, ⟨8, 0⟩, ⟨0, 55⟩], ⟨0, 127620⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨127620, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 43020⟩⟩, [12, 13, 14, 15], [28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨82, 0⟩, ⟨0, 8⟩, ⟨55, 0⟩], ⟨127620, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 31⟩, ⟨0, 55⟩], ⟨0, 127620⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 69⟩, ⟨0, 55⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 184212⟩⟩, [16, 17, 18, 19, 20, 21], [22, 23, 24]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 82⟩, ⟨0, 0⟩, ⟨0, 86⟩, ⟨0, 31⟩], ⟨0, 114036⟩⟩, [16, 17, 18, 19, 20, 21], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [18, 19, 22, 28, 29], [20, 21, 23, 30]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [22, 23], [24]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩], ⟨131580, 0⟩⟩, [22, 23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [25, 26], [27]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 13860⟩⟩, [28, 29, 30], [31, 32, 33]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩], ⟨4620, 0⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 13860⟩⟩, [31, 32], [33]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [10, 11, 11, 12, 12, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [11, 11, 12, 12, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [13, 14, 14, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [14, 14, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [15, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [19, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [6, 2, 2, 1, 1, 21, 21, 21, 22, 22, 22, 23, 23, 23, 23, 23, 23], [2, 2, 1, 1, 21, 21, 21, 22, 22, 22, 23, 23, 23, 23, 23, 23], [12, 24, 24, 21, 21, 21, 22, 22, 22, 23, 23, 23, 23, 23, 23], [24, 24, 21, 21, 21, 22, 22, 22, 23, 23, 23, 23, 23, 23], [7, 21, 21, 21, 22, 22, 22, 23, 23, 23, 23, 23, 23], [21, 21, 21, 22, 22, 22, 23, 23, 23, 23, 23, 23], [24, 25, 26, 26, 26, 23, 23, 23, 23, 23, 23], [25, 26, 26, 26, 23, 23, 23, 23, 23, 23], [26, 26, 26, 23, 23, 23, 23, 23, 23], [1, 27, 23, 23, 23, 23, 23, 23], [27, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23], [14, 24, 28, 28, 28], [24, 28, 28, 28], [28, 28, 28], [29, 30], [30], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0135 w150MassD6Chunk0135_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0135 w150MassD6Chunk0135_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0135 w150MassD6Chunk0135_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0135 w150MassD6Chunk0135_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0135 w150MassD6Chunk0135_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0136 w150MassD6Chunk0136_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0136 w150MassD6Chunk0136_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0136 w150MassD6Chunk0136_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0136 w150MassD6Chunk0136_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0136 w150MassD6Chunk0136_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0137 w150MassD6Chunk0137_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0137 w150MassD6Chunk0137_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0137 w150MassD6Chunk0137_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0137 w150MassD6Chunk0137_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0137 w150MassD6Chunk0137_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0138 w150MassD6Chunk0138_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0138 w150MassD6Chunk0138_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0138 w150MassD6Chunk0138_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0138 w150MassD6Chunk0138_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0138 w150MassD6Chunk0138_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0140 w150MassD6Chunk0140_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0140 w150MassD6Chunk0140_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0140 w150MassD6Chunk0140_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0140 w150MassD6Chunk0140_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0140 w150MassD6Chunk0140_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119917990764919169246286639897737861458785097450531130813481387602531581952⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_misc : w150D6Packet0096Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_vertices01 : sliceAll w150D6Packet0096Packet.geometry.vertices (fastVertexTest w150D6Packet0096Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_vertices02 : sliceAll w150D6Packet0096Packet.geometry.vertices (fastVertexTest w150D6Packet0096Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_vertices03 : sliceAll w150D6Packet0096Packet.geometry.vertices (fastVertexTest w150D6Packet0096Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_vertices04 : sliceAll w150D6Packet0096Packet.geometry.vertices (fastVertexTest w150D6Packet0096Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_vertices05 : sliceAll w150D6Packet0096Packet.geometry.vertices (fastVertexTest w150D6Packet0096Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_vertices_all : sliceLedger w150D6Packet0096Packet.geometry.vertices (fastVertexTest w150D6Packet0096Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0096_vertices01, w150D6Packet0096_vertices02, w150D6Packet0096_vertices03, w150D6Packet0096_vertices04, w150D6Packet0096_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_vertices_all_standard : sliceLedger w150D6Packet0096Packet.geometry.vertices (w150D6Packet0096Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0096_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_planes01 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_planes02 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_planes03 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_planes04 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_planes05 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_planes06 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_planes07 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_planes08 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_planes09 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_planes10 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_planes11 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 30 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_planes_all : sliceLedger w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0096_planes01, w150D6Packet0096_planes02, w150D6Packet0096_planes03, w150D6Packet0096_planes04, w150D6Packet0096_planes05, w150D6Packet0096_planes06, w150D6Packet0096_planes07, w150D6Packet0096_planes08, w150D6Packet0096_planes09, w150D6Packet0096_planes10, w150D6Packet0096_planes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_pairs01 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_pairs02 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_pairs03 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_pairs04 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_pairs05 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_pairs06 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_pairs07 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_pairs08 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_pairs09 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 32 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_pairs_all : sliceLedger (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0096_pairs01, w150D6Packet0096_pairs02, w150D6Packet0096_pairs03, w150D6Packet0096_pairs04, w150D6Packet0096_pairs05, w150D6Packet0096_pairs06, w150D6Packet0096_pairs07, w150D6Packet0096_pairs08, w150D6Packet0096_pairs09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes01 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes02 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes03 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes04 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes05 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes06 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes07 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes08 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes09 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes10 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes11 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes12 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volumes_all : sliceLedger (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0096_volumes01, w150D6Packet0096_volumes02, w150D6Packet0096_volumes03, w150D6Packet0096_volumes04, w150D6Packet0096_volumes05, w150D6Packet0096_volumes06, w150D6Packet0096_volumes07, w150D6Packet0096_volumes08, w150D6Packet0096_volumes09, w150D6Packet0096_volumes10, w150D6Packet0096_volumes11, w150D6Packet0096_volumes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0096 : List (ChamberPacket 5) := [w150D6Packet0096Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_checked : w150D6Packet0096.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0096_misc w150D6Packet0096_vertices_all_standard w150D6Packet0096_planes_all w150D6Packet0096_pairs_all w150D6Packet0096_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0096_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0096) 32651735040000000000000 1386507260800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0097 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7672, 7796, 8014, 8113, 8587, 10218], 14⟩, [⟨![558, 558, 566, 566, 566, 786], 1⟩, ⟨![558, 558, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩, ⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 7, 8], ![0, 1, 3, 4, 6, 7], ![0, 1, 3, 4, 5, 6], ![0, 9, 2, 3, 4, 5], ![0, 9, 3, 6, 7, 8], ![0, 9, 3, 4, 6, 7], ![0, 9, 3, 4, 5, 6], ![0, 9, 10, 6, 7, 8], ![0, 9, 10, 11, 7, 8], ![0, 9, 10, 11, 12, 8], ![0, 9, 10, 11, 13, 12]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 4⟩], ⟨0, 16740⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 50940⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 64116⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨16740, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨16740, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 55092⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨927, 0⟩, ⟨60, 0⟩, ⟨935, 0⟩, ⟨52, 0⟩, ⟨84, 0⟩], ⟨1156932, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 867⟩, ⟨0, 0⟩, ⟨0, 935⟩, ⟨0, 52⟩, ⟨0, 84⟩], ⟨0, 1089972⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 679⟩, ⟨0, 16⟩, ⟨0, 731⟩, ⟨0, 68⟩, ⟨0, 68⟩], ⟨0, 878532⟩⟩, [5, 6, 7], [11]⟩,
      ⟨⟨![⟨309, 0⟩, ⟨20, 0⟩, ⟨329, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨385644, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 867⟩, ⟨0, 867⟩, ⟨0, 1870⟩, ⟨0, 104⟩, ⟨0, 168⟩], ⟨0, 2179944⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 4⟩], ⟨0, 47838⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨0, 289⟩, ⟨0, 238⟩, ⟨0, 420⟩, ⟨0, 56⟩], ⟨0, 726648⟩⟩, [9], [10]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7, 8], [9, 7, 7, 7, 8], [7, 7, 7, 8], [10, 10, 11], [12, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0140 w150MassD6Chunk0140_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119917990764919169246286639897738035683356311933917107207826826355814694912⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0097_fast : w150D6Packet0097.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0097_checked : w150D6Packet0097.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0097_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0097_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0097) 32651735040000000000000 528005563200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0098 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6216, 7184, 7208, 7232, 7240, 8120], 12⟩, [⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨11, by decide⟩],
    161390602950985728260060282036213558722242144119034567232529964527291517450956998377089613968447638343293837865190948864⟩,
  ⟨⟨⟨![7414, 8226, 8258, 8290, 8732, 9480], 14⟩, [⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 4⟩, ⟨0, 39⟩], ⟨0, 77400⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 88⟩, ⟨0, 43⟩, ⟨0, 4⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨3960, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨3960, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722242144119034567232529977081494988224318526048668460383780470547995719594005233664⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0098_fast : w150D6Packet0098.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0098_checked : w150D6Packet0098.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0098_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0098_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0098) 32651735040000000000000 266649600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0099Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10820, 11532, 11580, 11928, 12588, 13552], 20⟩, [⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 9, 3, 6, 4, 5], ![0, 9, 3, 6, 7, 5], ![0, 9, 3, 8, 6, 7], ![0, 9, 10, 8, 6, 7], ![0, 9, 10, 11, 6, 7], ![0, 9, 10, 11, 12, 7], ![0, 9, 11, 6, 4, 5], ![0, 9, 11, 6, 7, 5], ![0, 9, 11, 13, 4, 5], ![0, 9, 11, 13, 14, 5], ![0, 9, 11, 12, 7, 5], ![0, 9, 11, 12, 14, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 9, 3, 4, 5], ![0, 15, 9, 13, 4, 5], ![0, 15, 9, 13, 14, 5]], [
      ⟨⟨![⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 57780⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 65⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 78012⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨0, 36180⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 4⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 57780⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 41⟩, ⟨0, 49⟩], ⟨0, 131580⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨49, 0⟩, ⟨0, 172⟩, ⟨0, 0⟩, ⟨0, 24⟩], ⟨0, 153108⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨0, 115⟩, ⟨0, 172⟩, ⟨0, 164⟩, ⟨0, 188⟩], ⟨0, 448308⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 741⟩, ⟨0, 845⟩, ⟨0, 104⟩, ⟨32, 0⟩, ⟨0, 136⟩], ⟨0, 1014156⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 41⟩, ⟨16, 0⟩, ⟨24, 0⟩, ⟨16, 0⟩], ⟨0, 7836⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨51036, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 2⟩, ⟨55, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨106200, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨114036, 0⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨106200, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨2, 0⟩, ⟨0, 39⟩, ⟨6, 0⟩, ⟨0, 2⟩], ⟨0, 40236⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨121, 0⟩, ⟨82, 0⟩, ⟨78, 0⟩, ⟨117, 0⟩, ⟨133, 0⟩], ⟨312672, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨14, 0⟩, ⟨0, 39⟩, ⟨24, 0⟩, ⟨16, 0⟩], ⟨0, 7836⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [12, 18], [13, 19]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 51036⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨119, 0⟩, ⟨78, 0⟩, ⟨78, 0⟩, ⟨111, 0⟩, ⟨127, 0⟩], ⟨301872, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 3372⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [13, 14, 14, 15, 15, 9, 9, 9, 9], [14, 14, 15, 15, 9, 9, 9, 9], [16, 17, 17, 9, 9, 9, 9], [17, 17, 9, 9, 9, 9], [18, 9, 9, 9, 9], [9, 9, 9, 9], [19, 19, 19], [20, 20], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨20, by decide⟩],
    161390602950985728260060282036213558722242144119034567232529977081494991147321800710474296791111450354334090772279721984⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_misc : w150D6Packet0099Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_vertices01 : sliceAll w150D6Packet0099Packet.geometry.vertices (fastVertexTest w150D6Packet0099Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_vertices02 : sliceAll w150D6Packet0099Packet.geometry.vertices (fastVertexTest w150D6Packet0099Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_vertices03 : sliceAll w150D6Packet0099Packet.geometry.vertices (fastVertexTest w150D6Packet0099Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_vertices04 : sliceAll w150D6Packet0099Packet.geometry.vertices (fastVertexTest w150D6Packet0099Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_vertices_all : sliceLedger w150D6Packet0099Packet.geometry.vertices (fastVertexTest w150D6Packet0099Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0099_vertices01, w150D6Packet0099_vertices02, w150D6Packet0099_vertices03, w150D6Packet0099_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_vertices_all_standard : sliceLedger w150D6Packet0099Packet.geometry.vertices (w150D6Packet0099Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0099_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_planes01 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_planes02 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_planes03 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_planes04 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_planes05 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_planes06 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_planes07 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_planes_all : sliceLedger w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0099_planes01, w150D6Packet0099_planes02, w150D6Packet0099_planes03, w150D6Packet0099_planes04, w150D6Packet0099_planes05, w150D6Packet0099_planes06, w150D6Packet0099_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_pairs01 : sliceAll (List.range w150D6Packet0099Packet.geometry.faces.length) w150D6Packet0099Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_pairs02 : sliceAll (List.range w150D6Packet0099Packet.geometry.faces.length) w150D6Packet0099Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_pairs03 : sliceAll (List.range w150D6Packet0099Packet.geometry.faces.length) w150D6Packet0099Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_pairs04 : sliceAll (List.range w150D6Packet0099Packet.geometry.faces.length) w150D6Packet0099Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_pairs05 : sliceAll (List.range w150D6Packet0099Packet.geometry.faces.length) w150D6Packet0099Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_pairs_all : sliceLedger (List.range w150D6Packet0099Packet.geometry.faces.length) w150D6Packet0099Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0099_pairs01, w150D6Packet0099_pairs02, w150D6Packet0099_pairs03, w150D6Packet0099_pairs04, w150D6Packet0099_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_volumes01 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_volumes02 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_volumes03 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_volumes04 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_volumes05 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_volumes06 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_volumes07 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_volumes_all : sliceLedger (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0099_volumes01, w150D6Packet0099_volumes02, w150D6Packet0099_volumes03, w150D6Packet0099_volumes04, w150D6Packet0099_volumes05, w150D6Packet0099_volumes06, w150D6Packet0099_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0099 : List (ChamberPacket 5) := [w150D6Packet0099Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_checked : w150D6Packet0099.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0099_misc w150D6Packet0099_vertices_all_standard w150D6Packet0099_planes_all w150D6Packet0099_pairs_all w150D6Packet0099_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0099_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0099) 32651735040000000000000 4618752000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0100 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5580, 5596, 5612, 6027, 6409, 6776], 10⟩, [⟨![558, 558, 558, 625, 625, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 8, 4, 5], ![0, 6, 3, 8, 9, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 35⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 35⟩, ⟨0, 43⟩], ⟨0, 68280⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨114036, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨76, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨114036, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 76⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 43⟩], ⟨0, 114036⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨25, by decide⟩],
    161390602950985728260060282036213558722242144119034567232529977081494991146608176864121317009038632398138018391176249344⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0100_fast : w150D6Packet0100.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0100_checked : w150D6Packet0100.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0100_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0100_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0100) 32651735040000000000000 176025600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0101Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12082, 12518, 12816, 13047, 13817, 14920], 22⟩, [⟨![1674, 1674, 1808, 1808, 1808, 2028], 3⟩, ⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![562, 562, 600, 600, 600, 676], 1⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 1, 8, 9, 3, 6], ![0, 10, 11, 12, 3, 13], ![0, 10, 11, 12, 2, 3], ![0, 10, 11, 3, 14, 13], ![0, 10, 11, 3, 6, 14], ![0, 10, 11, 2, 3, 6], ![0, 10, 11, 2, 7, 6], ![0, 10, 8, 2, 3, 6], ![0, 10, 8, 2, 7, 6], ![0, 10, 8, 9, 3, 6], ![0, 10, 9, 3, 14, 13], ![0, 10, 9, 3, 6, 14], ![0, 10, 9, 15, 14, 13], ![0, 11, 12, 3, 13, 16], ![0, 11, 12, 3, 16, 4], ![0, 11, 12, 2, 3, 4], ![0, 11, 3, 14, 13, 16], ![0, 11, 3, 14, 17, 16], ![0, 11, 3, 17, 16, 4], ![0, 11, 3, 17, 4, 5], ![0, 11, 3, 6, 14, 17], ![0, 11, 3, 6, 17, 5], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 2, 7, 6, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 6540⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 6540⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩], ⟨0, 81360⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨86, 0⟩, ⟨0, 0⟩, ⟨86, 0⟩, ⟨31, 0⟩], ⟨118500, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [3, 12], [4, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [3, 4, 12, 13], [5, 14]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨114036, 0⟩⟩, [6, 18, 21, 22], [7, 19, 23, 24]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 63⟩, ⟨0, 55⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 184212⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 4⟩, ⟨0, 94⟩, ⟨0, 37⟩], ⟨0, 131580⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 90⟩, ⟨0, 4⟩, ⟨0, 94⟩, ⟨0, 37⟩], ⟨0, 131580⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 69⟩, ⟨0, 55⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 184212⟩⟩, [6, 7, 8, 9, 10, 11], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨12, 0⟩, ⟨55, 0⟩, ⟨67, 0⟩, ⟨67, 0⟩], ⟨120600, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [8, 21, 22], [9, 25, 26]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩], ⟨131580, 0⟩⟩, [8, 9, 25], [10, 11, 26]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨90, 0⟩, ⟨131, 0⟩, ⟨41, 0⟩, ⟨98, 0⟩], ⟨263160, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩], ⟨0, 131580⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨285, 0⟩, ⟨345, 0⟩, ⟨301, 0⟩, ⟨301, 0⟩, ⟨343, 0⟩], ⟨921060, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 285⟩, ⟨0, 345⟩, ⟨0, 275⟩, ⟨0, 327⟩, ⟨0, 343⟩], ⟨0, 921060⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨2145, 0⟩, ⟨1677, 0⟩, ⟨0, 0⟩, ⟨0, 688⟩, ⟨0, 248⟩], ⟨1568580, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 825⟩, ⟨0, 809⟩, ⟨0, 0⟩, ⟨0, 1634⟩, ⟨0, 589⟩], ⟨0, 2251500⟩⟩, [18, 19, 20], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨52, 0⟩, ⟨273, 0⟩, ⟨245, 0⟩, ⟨301, 0⟩], ⟨522600, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨825, 0⟩, ⟨653, 0⟩, ⟨0, 0⟩, ⟨0, 172⟩, ⟨0, 62⟩], ⟨683700, 0⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 86⟩, ⟨0, 31⟩], ⟨0, 114036⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [23, 24], [25, 26]⟩,
      ⟨⟨![⟨0, 825⟩, ⟨0, 1169⟩, ⟨0, 1650⟩, ⟨0, 3644⟩, ⟨0, 2599⟩], ⟨0, 5869500⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨1650, 0⟩, ⟨1306, 0⟩, ⟨825, 0⟩, ⟨0, 1169⟩, ⟨0, 124⟩], ⟨1367400, 0⟩⟩, [27, 28], [29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 14, 14, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [14, 14, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [15, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [5, 6, 16, 16, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [6, 16, 16, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [16, 16, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [17, 18, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [18, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [7, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21], [19, 20, 20, 20, 20, 20, 20, 21, 21, 21], [20, 20, 20, 20, 20, 20, 21, 21, 21], [22, 7, 7, 13, 13, 23, 23, 23], [7, 7, 13, 13, 23, 23, 23], [24, 25, 25, 23, 23, 23], [25, 25, 23, 23, 23], [14, 23, 23, 23], [23, 23, 23], [26, 27], [27], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨18, by decide⟩],
    161390602950985728260060282036213558722242144119034567232529977081494991147366402200871355502093321334420584501885272064⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_misc : w150D6Packet0101Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_vertices01 : sliceAll w150D6Packet0101Packet.geometry.vertices (fastVertexTest w150D6Packet0101Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_vertices02 : sliceAll w150D6Packet0101Packet.geometry.vertices (fastVertexTest w150D6Packet0101Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_vertices03 : sliceAll w150D6Packet0101Packet.geometry.vertices (fastVertexTest w150D6Packet0101Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_vertices04 : sliceAll w150D6Packet0101Packet.geometry.vertices (fastVertexTest w150D6Packet0101Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_vertices05 : sliceAll w150D6Packet0101Packet.geometry.vertices (fastVertexTest w150D6Packet0101Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_vertices_all : sliceLedger w150D6Packet0101Packet.geometry.vertices (fastVertexTest w150D6Packet0101Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0101_vertices01, w150D6Packet0101_vertices02, w150D6Packet0101_vertices03, w150D6Packet0101_vertices04, w150D6Packet0101_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_vertices_all_standard : sliceLedger w150D6Packet0101Packet.geometry.vertices (w150D6Packet0101Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0101_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_planes01 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_planes02 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_planes03 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_planes04 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_planes05 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_planes06 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_planes07 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_planes08 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_planes09 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_planes10 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 27 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_planes_all : sliceLedger w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0101_planes01, w150D6Packet0101_planes02, w150D6Packet0101_planes03, w150D6Packet0101_planes04, w150D6Packet0101_planes05, w150D6Packet0101_planes06, w150D6Packet0101_planes07, w150D6Packet0101_planes08, w150D6Packet0101_planes09, w150D6Packet0101_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_pairs01 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_pairs02 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_pairs03 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_pairs04 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_pairs05 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_pairs06 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_pairs07 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_pairs08 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_pairs_all : sliceLedger (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0101_pairs01, w150D6Packet0101_pairs02, w150D6Packet0101_pairs03, w150D6Packet0101_pairs04, w150D6Packet0101_pairs05, w150D6Packet0101_pairs06, w150D6Packet0101_pairs07, w150D6Packet0101_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_volumes01 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_volumes02 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_volumes03 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_volumes04 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_volumes05 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_volumes06 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_volumes07 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_volumes08 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_volumes09 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_volumes10 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_volumes_all : sliceLedger (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0101_volumes01, w150D6Packet0101_volumes02, w150D6Packet0101_volumes03, w150D6Packet0101_volumes04, w150D6Packet0101_volumes05, w150D6Packet0101_volumes06, w150D6Packet0101_volumes07, w150D6Packet0101_volumes08, w150D6Packet0101_volumes09, w150D6Packet0101_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0101 : List (ChamberPacket 5) := [w150D6Packet0101Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_checked : w150D6Packet0101.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0101_misc w150D6Packet0101_vertices_all_standard w150D6Packet0101_planes_all w150D6Packet0101_pairs_all w150D6Packet0101_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0101_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0101) 32651735040000000000000 24989465600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0102Packet : ChamberPacket 5 :=
  ⟨⟨⟨![15706, 15922, 16030, 16202, 16942, 19998], 28⟩, [⟨![2924, 2924, 2924, 2924, 2924, 3380], 5⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![562, 562, 600, 600, 600, 676], 1⟩, ⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 600, 600, 600, 684], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 566, 566, 566, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩, ⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![566, 566, 566, 566, 660, 676], 1⟩, ⟨![2814, 2814, 2814, 2814, 2814, 3930], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 7, 4], ![0, 1, 8, 9, 3, 4], ![0, 1, 8, 9, 4, 10], ![0, 1, 8, 7, 4, 10], ![0, 1, 8, 7, 11, 10], ![0, 1, 7, 4, 12, 10], ![0, 1, 7, 4, 5, 12], ![0, 1, 7, 11, 12, 10], ![0, 13, 7, 4, 12, 10], ![0, 13, 7, 4, 5, 12], ![0, 13, 7, 11, 12, 10], ![0, 13, 14, 15, 16, 17], ![0, 13, 14, 11, 12, 10], ![0, 13, 14, 15, 12, 10], ![0, 13, 14, 15, 16, 10], ![0, 18, 2, 3, 4, 5], ![0, 18, 2, 3, 6, 5], ![0, 18, 2, 7, 4, 5], ![0, 18, 13, 7, 4, 5], ![0, 19, 14, 15, 16, 17]], [
      ⟨⟨![⟨90, 0⟩, ⟨180, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨98, 0⟩], ⟨263160, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 90⟩, ⟨2, 0⟩, ⟨0, 43⟩, ⟨0, 49⟩], ⟨0, 131580⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 45⟩, ⟨94, 0⟩, ⟨94, 0⟩, ⟨37, 0⟩], ⟨131580, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩], ⟨0, 131580⟩⟩, [0, 1, 2, 3, 4], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 57⟩, ⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 184212⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 94⟩, ⟨0, 94⟩, ⟨0, 37⟩], ⟨0, 131580⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 114⟩, ⟨0, 114⟩, ⟨0, 389⟩, ⟨0, 389⟩, ⟨0, 389⟩], ⟨0, 815796⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨4, 0⟩, ⟨94, 0⟩, ⟨37, 0⟩], ⟨131580, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 51⟩, ⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 184212⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 43⟩], ⟨0, 114036⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 63⟩, ⟨0, 55⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 184212⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 315⟩, ⟨0, 315⟩, ⟨0, 275⟩, ⟨0, 327⟩, ⟨0, 343⟩], ⟨0, 921060⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨993, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨469, 0⟩], ⟨1043868, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 969⟩, ⟨0, 2979⟩, ⟨871, 0⟩, ⟨0, 871⟩, ⟨0, 1407⟩], ⟨0, 3131604⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 27⟩, ⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 149124⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 969⟩, ⟨0, 969⟩, ⟨0, 1139⟩, ⟨0, 871⟩, ⟨0, 1407⟩], ⟨0, 3131604⟩⟩, [12, 13, 14], [16, 17, 18]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨67, 0⟩], ⟨149124, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18], [19, 20, 21, 22]⟩,
      ⟨⟨![⟨141, 0⟩, ⟨141, 0⟩, ⟨0, 134⟩, ⟨0, 134⟩, ⟨0, 134⟩], ⟨0, 70176⟩⟩, [12, 13, 14, 15, 16, 17, 18], [23]⟩,
      ⟨⟨![⟨0, 2397⟩, ⟨0, 2397⟩, ⟨2278, 0⟩, ⟨4020, 0⟩, ⟨536, 0⟩], ⟨1192992, 0⟩⟩, [15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 3876⟩, ⟨54213, 0⟩, ⟨0, 62645⟩, ⟨0, 3484⟩, ⟨0, 5628⟩], ⟨0, 12526416⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨50337, 0⟩, ⟨50337, 0⟩, ⟨0, 125290⟩, ⟨0, 6968⟩, ⟨0, 11256⟩], ⟨0, 25052832⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [19, 20], [21]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [19, 20, 21], [22]⟩,
      ⟨⟨![⟨0, 188⟩, ⟨0, 188⟩, ⟨0, 188⟩, ⟨0, 188⟩, ⟨0, 463⟩], ⟨0, 710532⟩⟩, [19, 20, 21, 22], [23]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [7, 8, 8, 3, 3, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [8, 8, 3, 3, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [10, 11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [12, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [13, 14, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [14, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [15, 16, 17, 18, 18, 18, 19, 19, 19, 19, 20], [16, 17, 18, 18, 18, 19, 19, 19, 19, 20], [17, 18, 18, 18, 19, 19, 19, 19, 20], [21, 21, 21, 19, 19, 19, 19, 20], [22, 22, 19, 19, 19, 19, 20], [23, 19, 19, 19, 19, 20], [19, 19, 19, 19, 20], [24, 25, 26, 27], [25, 26, 27], [26, 27], [27], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨13, by decide⟩],
    161390602950985728260060282036213558722242144119034567232529977081494991147366576425442569985479297728766023255168385024⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_misc : w150D6Packet0102Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_vertices01 : sliceAll w150D6Packet0102Packet.geometry.vertices (fastVertexTest w150D6Packet0102Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_vertices02 : sliceAll w150D6Packet0102Packet.geometry.vertices (fastVertexTest w150D6Packet0102Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_vertices03 : sliceAll w150D6Packet0102Packet.geometry.vertices (fastVertexTest w150D6Packet0102Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_vertices04 : sliceAll w150D6Packet0102Packet.geometry.vertices (fastVertexTest w150D6Packet0102Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_vertices05 : sliceAll w150D6Packet0102Packet.geometry.vertices (fastVertexTest w150D6Packet0102Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_vertices_all : sliceLedger w150D6Packet0102Packet.geometry.vertices (fastVertexTest w150D6Packet0102Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0102_vertices01, w150D6Packet0102_vertices02, w150D6Packet0102_vertices03, w150D6Packet0102_vertices04, w150D6Packet0102_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_vertices_all_standard : sliceLedger w150D6Packet0102Packet.geometry.vertices (w150D6Packet0102Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0102_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_planes01 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_planes02 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_planes03 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_planes04 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_planes05 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_planes06 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_planes07 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_planes08 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_planes09 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_planes10 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 27 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_planes_all : sliceLedger w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0102_planes01, w150D6Packet0102_planes02, w150D6Packet0102_planes03, w150D6Packet0102_planes04, w150D6Packet0102_planes05, w150D6Packet0102_planes06, w150D6Packet0102_planes07, w150D6Packet0102_planes08, w150D6Packet0102_planes09, w150D6Packet0102_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_pairs01 : sliceAll (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_pairs02 : sliceAll (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_pairs03 : sliceAll (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_pairs04 : sliceAll (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_pairs05 : sliceAll (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_pairs06 : sliceAll (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_pairs_all : sliceLedger (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0102_pairs01, w150D6Packet0102_pairs02, w150D6Packet0102_pairs03, w150D6Packet0102_pairs04, w150D6Packet0102_pairs05, w150D6Packet0102_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_volumes01 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_volumes02 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_volumes03 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_volumes04 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_volumes05 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_volumes06 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_volumes07 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_volumes08 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_volumes_all : sliceLedger (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0102_volumes01, w150D6Packet0102_volumes02, w150D6Packet0102_volumes03, w150D6Packet0102_volumes04, w150D6Packet0102_volumes05, w150D6Packet0102_volumes06, w150D6Packet0102_volumes07, w150D6Packet0102_volumes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0102 : List (ChamberPacket 5) := [w150D6Packet0102Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_checked : w150D6Packet0102.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0102_misc w150D6Packet0102_vertices_all_standard w150D6Packet0102_planes_all w150D6Packet0102_pairs_all w150D6Packet0102_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0102_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0102) 32651735040000000000000 400022078400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0103 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3135, 3225, 3270, 3300, 3360, 5310], 6⟩, [⟨![540, 540, 540, 540, 540, 900], 1⟩, ⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![528, 528, 528, 558, 558, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨14, by decide⟩],
    161390602950985728260060282036213558722005001921163633805398438822305204430364896480034488251819142679895410306497642496⟩,
  ⟨⟨⟨![3018, 3102, 3144, 3468, 3524, 5344], 6⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![524, 524, 524, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨15, by decide⟩],
    161390602950985728260060282036213558722005001921163640545385105609965153051446742068351440467240097292654686218135535616⟩,
  ⟨⟨⟨![5145, 5319, 5406, 5580, 5696, 8854], 10⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![524, 524, 524, 564, 564, 900], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![528, 528, 528, 558, 558, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨7860, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 11160⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 11160⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 11160⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163633805398438822305204384692970313443772057953991657511565942249750528⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0103_fast : w150D6Packet0103.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0103_checked : w150D6Packet0103.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0103_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0103_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0103) 32651735040000000000000 354294000000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0104 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2938, 3016, 3244, 3400, 3641, 5361], 6⟩, [⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640545487949644794735273728173953084793727264115336632528510235181056⟩,
  ⟨⟨⟨![4964, 5126, 5306, 5746, 5953, 8905], 10⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722005001921163640545385105609962159896093488379174959320702694345030430868287520768⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0104_fast : w150D6Packet0104.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0104_checked : w150D6Packet0104.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0104_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0104_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0104) 32651735040000000000000 619885807200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0105 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6095, 6347, 6560, 6664, 6919, 10615], 12⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨31, 0⟩, ⟨3, 0⟩, ⟨13, 0⟩], ⟨41436, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨8976, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 2⟩], ⟨0, 2232⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 2⟩], ⟨0, 2232⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 2, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722005001921163633805398438822302211229339716624267290911416588709887310592401735680⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0105_fast : w150D6Packet0105.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0105_checked : w150D6Packet0105.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0105_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0105_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0105) 32651735040000000000000 265849192800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0106 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5085, 5184, 6550, 6808, 6937, 9036], 11⟩, [⟨![456, 456, 634, 634, 634, 786], 1⟩, ⟨![456, 456, 600, 600, 600, 888], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨64, 0⟩], ⟨103572, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨13, 0⟩, ⟨47, 0⟩, ⟨30, 0⟩], ⟨103572, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩], ⟨34524, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨17262, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094140464608594349693545186699115357180176964387343408562176⟩,
  ⟨⟨⟨![4638, 4794, 5606, 5978, 6164, 8820], 10⟩, [⟨![456, 456, 596, 596, 596, 900], 1⟩, ⟨![456, 456, 600, 600, 600, 888], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 13⟩], ⟨0, 24084⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 15⟩], ⟨0, 24084⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 8028⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 8028⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094140464608594349867769757913598743156571309826096691675136⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0106_fast : w150D6Packet0106.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0106_checked : w150D6Packet0106.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0106_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0106_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0106) 32651735040000000000000 2419050833100 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0107 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5147, 5246, 6512, 6770, 6961, 8964], 11⟩, [⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 25⟩, ⟨0, 25⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 12⟩], ⟨0, 15900⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨13, 0⟩, ⟨47, 0⟩, ⟨0, 12⟩], ⟨37548, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩], ⟨12516, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 2⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 2⟩], ⟨6258, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0147 w150MassD6Chunk0147_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094140440663351523664031774849943057961318336827414269657088⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0107_fast : w150D6Packet0107.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0107_checked : w150D6Packet0107.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0107_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0107_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0107) 32651735040000000000000 445324740300 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0108 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6636, 6870, 7710, 8238, 8637, 12309], 14⟩, [⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 10, 9, 3, 4, 5], ![0, 10, 11, 2, 6, 7], ![0, 10, 11, 12, 2, 7], ![0, 10, 11, 12, 13, 2], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 2, 6, 7, 5]], [
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 17⟩], ⟨0, 26892⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨33, 0⟩, ⟨16, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩], ⟨80676, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨6516, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩], ⟨23580, 0⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 17⟩], ⟨0, 26892⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 7⟩, ⟨0, 13⟩], ⟨0, 13968⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 38⟩, ⟨0, 32⟩, ⟨0, 38⟩], ⟨0, 81468⟩⟩, [5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 42⟩], ⟨0, 63612⟩⟩, [5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 4⟩], ⟨0, 22320⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩], ⟨22320, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 112⟩, ⟨0, 112⟩, ⟨0, 85⟩, ⟨0, 75⟩, ⟨0, 224⟩], ⟨0, 339264⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 214⟩, ⟨0, 85⟩, ⟨0, 75⟩, ⟨0, 224⟩], ⟨0, 339264⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 3, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5, 5, 5], [6, 6, 6, 7, 7, 7], [8, 8, 9, 9, 9], [10, 9, 9, 9], [9, 9, 9], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0148 w150MassD6Chunk0148_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094140440663351523838256346064426443937712682266167552770048⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0108_fast : w150D6Packet0108.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0108_checked : w150D6Packet0108.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0108_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0108_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0108) 32651735040000000000000 1757188015200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0109 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5231, 5330, 6473, 6815, 6877, 8874], 11⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨13, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨10824, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 12⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨11, 0⟩], ⟨16884, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0149 w150MassD6Chunk0149_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640545372250105608087973888978457865015536496540326734729772321996800⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0109_fast : w150D6Packet0109.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0109_checked : w150D6Packet0109.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0109_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0109_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0109) 32651735040000000000000 209128740300 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0110 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7727, 8045, 8684, 9529, 9652, 13963], 16⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 11, 10], ![0, 6, 1, 3, 4, 5], ![0, 6, 12, 7, 11, 10], ![0, 6, 12, 7, 9, 10], ![0, 6, 12, 13, 9, 10], ![0, 14, 7, 3, 4, 5], ![0, 14, 7, 8, 4, 5], ![0, 14, 7, 8, 9, 10], ![0, 14, 7, 8, 9, 5], ![0, 14, 7, 8, 11, 10], ![0, 14, 2, 3, 4, 5], ![0, 14, 8, 11, 10, 15]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 11⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 20484⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 6516⟩⟩, [0], [10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 321⟩, ⟨0, 120⟩, ⟨0, 320⟩, ⟨0, 136⟩], ⟨0, 508896⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 168⟩, ⟨0, 193⟩, ⟨0, 17⟩], ⟨0, 234360⟩⟩, [1], [5]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨15, 0⟩, ⟨40, 0⟩, ⟨17, 0⟩], ⟨63612, 0⟩⟩, [1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 17⟩], ⟨0, 22320⟩⟩, [1, 2, 3, 4, 5], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 23580⟩⟩, [1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 269⟩, ⟨0, 280⟩, ⟨0, 280⟩, ⟨0, 304⟩], ⟨0, 651744⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 107⟩, ⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 112⟩], ⟨0, 169632⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 8928⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨2, 0⟩], ⟨11160, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 20⟩, ⟨0, 34⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 82584⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 17⟩], ⟨0, 22320⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 51⟩, ⟨0, 15⟩, ⟨0, 50⟩, ⟨0, 16⟩], ⟨0, 80676⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 40⟩, ⟨0, 2⟩], ⟨0, 56700⟩⟩, [10], [14]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨33, 0⟩, ⟨15, 0⟩, ⟨50, 0⟩, ⟨16, 0⟩], ⟨80676, 0⟩⟩, [10, 11, 12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 41436⟩⟩, [10, 11, 12, 13, 14], [16]⟩,
      ⟨⟨![⟨0, 595⟩, ⟨0, 1063⟩, ⟨0, 595⟩, ⟨0, 1050⟩, ⟨0, 608⟩], ⟨0, 2128788⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 289⟩, ⟨0, 85⟩, ⟨0, 150⟩, ⟨0, 224⟩], ⟨0, 457164⟩⟩, [11], [13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 41436⟩⟩, [11, 12, 13], [14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨4, 0⟩], ⟨45900, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 7632⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 3, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6], [7, 8, 9, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6], [10, 9, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6], [9, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6], [4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6], [11, 11, 11, 6, 6, 6, 6, 6, 6, 6], [12, 13, 6, 6, 6, 6, 6, 6, 6], [13, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6], [14, 14, 14, 15, 16, 17], [18, 19, 20, 16, 17], [21, 20, 16, 17], [20, 16, 17], [16, 17], [22], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0150 w150MassD6Chunk0150_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0151 w150MassD6Chunk0151_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640545372250105608087973889152682436230019882516721080168525605109760⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0110_fast : w150D6Packet0110.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0110_checked : w150D6Packet0110.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0110_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0110_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0110) 32651735040000000000000 1388362420800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0111 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6845, 6962, 8384, 8495, 8584, 11130], 14⟩, [⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![486, 486, 600, 600, 600, 828], 1⟩, ⟨![507, 507, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 3], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 3, 4, 5], ![0, 9, 6, 7, 8, 3], ![0, 9, 6, 7, 3, 4], ![0, 9, 6, 3, 4, 5], ![0, 9, 10, 11, 8, 3], ![0, 9, 10, 7, 8, 3], ![0, 9, 10, 7, 3, 4]], [
      ⟨⟨![⟨30, 0⟩, ⟨0, 12⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 21⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨23400, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 19⟩, ⟨0, 15⟩], ⟨0, 42210⟩⟩, [1, 4, 8], [2, 5, 9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 55⟩], ⟨0, 84420⟩⟩, [1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨55, 0⟩], ⟨70272, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 38⟩, ⟨0, 30⟩], ⟨0, 70272⟩⟩, [7], [8, 9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 3, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [5, 5], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0152 w150MassD6Chunk0152_checked ⟨13, by decide⟩],
    161390602950985728260060282036213558722005001921163633805385583317948139307135206702957347127210434691591609496436211712⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0111_fast : w150D6Packet0111.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0111_checked : w150D6Packet0111.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0111_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0111_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0111) 32651735040000000000000 52143037200 = true := by decide +kernel

end Goldbach.DS7.Finite
